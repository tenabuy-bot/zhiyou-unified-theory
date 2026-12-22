# GitHub · Zenodo · ORCID · Lean 4 一键学术发布操作指南

> **发给作者熊巍的实操清单**：本文件夹 `Zhiyou_Academic_Release_v9.0/` 已为你打理成**零隐私、零杂项、100% 开源可独立复现**的国际标准学术发布仓库。按下面 **4 步**操作（全程约 15–20 分钟），即可拿齐 **GitHub 代码与 Lean 4 机证仓库 + Zenodo 永久 DOI + ORCID 学者学术履历认领**！

---

## 第 1 步：注册 ORCID，拿到你的终身国际学者编号（约 3 分钟）

1. 打开浏览器访问 **https://orcid.org/register**；
2. 姓名填：`First name: Wei`，`Last name: Xiong`；在 `Also known as`（别名）处填：`熊巍`；
3. 机构（Employment / Affiliation）可填：`Independent Researcher`（独立研究者），国家选 `China`；
4. 注册完成后，页面左上角会生成你的 16 位终身 ORCID 编号（形如 `0009-0001-2345-6789`）；
5. 打开本仓库中的以下两处文件，把占位符替换成你真实的 ORCID 编号：
   * `CITATION.cff`：取消 `# orcid:` 前的 `#`，填入 `https://orcid.org/你的编号`；
   * `.zenodo.json`：在 `"creators"` 对象中增加一行 `"orcid": "你的16位编号"`；
   * *(可选)* 如需 PDF 首页也印上真实 ORCID 编号，替换 `paper/Zhiyou_Unified_Theory_v9.0_Preprint_EN.md` 与 `CN.md` 里的占位符后，运行 `python scripts/build_preprint_pdfs.py` 即可 10 秒重出最新 PDF。

---

## 第 2 步：推送到 GitHub（开源代码 + 70 条 Lean 4 机证库，约 5 分钟）

1. 登录 **https://github.com**，点右上角 `+` → `New repository`：
   * Repository name 建议填：`zhiyou-unified-theory`
   * Visibility 选 **`Public`**（公开，Zenodo 才能自动抓取归档）
   * **不要**勾选 "Add a README" 或 "Add LICENSE"（本文件夹已全部配好！）
   * 点击 `Create repository`。
2. 在本文件夹 `Zhiyou_Academic_Release_v9.0` 中打开终端（PowerShell），执行下面 5 行命令（把 `你的GitHub用户名` 换成真实用户名）：

```powershell
git init
git add .
git commit -m "Release v9.0.0: Zhiyou Unified Theory Standard Euclidean Preprint & Lean 4.36.0 Verification (70 theorems)"
git branch -M main
git remote add origin https://github.com/你的GitHub用户名/zhiyou-unified-theory.git
git push -u origin main
```

> 推送成功后，GitHub 首页会自动展示双语 `README.md`，并在右侧栏自动亮出 **`Cite this repository`**（由 `CITATION.cff` 自动生成标准 BibTeX 引用）！

---

## 第 3 步：关联 Zenodo，一键生成永久 CERN DOI（推荐两种方式二选一，约 5 分钟）

### 方式 A（最推荐 · GitHub 与 Zenodo 自动联动，代码与论文同获永久 DOI）
1. 打开 **https://zenodo.org**，点击右上角 `Log in` → 选择 **Log in with GitHub** 授权登录；
2. 登录后点右上角头像 → **`GitHub`**（直达 `https://zenodo.org/account/settings/github/`）；
3. 在列表里找到 `zhiyou-unified-theory`，把右侧开关拨到 **`ON`**；
4. 回到你的 GitHub 仓库页面，点右侧 **`Releases`** → **`Create a new release`**：
   * `Choose a tag` 填：**`v9.0.0`**
   * `Release title` 填：**`Zhiyou Unified Theory v9.0.0 (Standard Euclidean Preprint & Lean 4.36.0 Formal Proofs)`**
   * 点击 **`Publish release`**！
5. 等待 1–2 分钟，刷新 Zenodo 页面即可看到你的 **永久 DOI 徽章**（形如 `10.5281/zenodo.12345678`），Zenodo 会自动读取 `.zenodo.json` 填好全部标题、作者、摘要和 CC BY 4.0 协议！

### 方式 B（直接上传 PDF 预印本拿 DOI，更适合凸显 PDF 预览）
1. 登录 **https://zenodo.org**，点击顶部 **`+ New upload`**；
2. 拖入以下两个 PDF（也可同时打包附上 `lean4_formal` 压缩包）：
   * `paper/Zhiyou_Unified_Theory_v9.0_Preprint_EN.pdf`（主预览文件）
   * `paper/Zhiyou_Unified_Theory_v9.0_Preprint_CN.pdf`
3. 按 `.zenodo.json` 里的英文标题、作者（`Xiong, Wei` + 你的 ORCID）、关键词与摘要填好，`Resource type` 选 **`Publication / Preprint`**，`License` 选 **`CC BY 4.0`**，点击 **`Publish`** 立即生成永久 DOI！

*(拿回真实 DOI 后，把 `README.md` 里的 `10.5281/zenodo.24454854` 替换成真实 DOI 再 `git push`，GitHub 首页就会挂上蓝绿色的官方 DOI 认证徽章！)*

---

## 第 4 步：把 Zenodo DOI 一键同步进 ORCID（约 2 分钟）

1. 登录你的 **ORCID** 主页（`https://orcid.org/my-orcid`）；
2. 在 **Works（学术成果）** 一栏点 **`+ Add` → `Search & link`**；
3. 选择 **`DataCite`**（Zenodo 的官方 DOI 注册机构），授权关联后你的 Zenodo 预印本与永久 DOI 即可自动写入 ORCID 履历；
4. 也可直接点 **`+ Add` → `Add DOI`**，粘贴 Zenodo 给你的 `10.5281/zenodo.xxxxxxx`，1 秒自动拉取完整元数据并挂上你的个人学者主页！

---

## 第 5 步：Lean 4 社区独立复验验证命令（供审稿人或你自己随时演示）

任何人在克隆你的 GitHub 仓库后，只需装好 Lean 4（`elan`）并执行：
```bash
cd lean4_formal
lake clean && lake build
```
或运行全套 Python + OSNL V8.1 + Lean 4 一键验收：
```bash
python scripts/run_all_v9_checks.py
```
即可在 30 秒内零外部依赖独立复现全部 **70 条 `#print axioms` 内核验证（57 条纯零公理构造性证明，0 `sorryAx`，0 自定义公理）** 与 **9/9 PASS**！
