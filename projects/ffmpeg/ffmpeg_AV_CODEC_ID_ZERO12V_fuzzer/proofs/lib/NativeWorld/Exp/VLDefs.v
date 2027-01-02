From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BigV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvST.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LinDrv.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.WireEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation mc6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_check native_image_ctx) (only parsing).
Local Notation mc_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_check native_image_ctx) (only parsing).
Local Notation ms6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_check native_image_ctx) (only parsing).
Local Notation ms_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_check native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pm6_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rn6_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_hints native_image_ctx) (only parsing).
Local Notation rn_check5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 native_image_ctx) (only parsing).
Local Notation scan_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.scan_pre native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* VLDefs: computation only (no lemmas).  The whole-harness certificate for VNULL's LLVMFuzzerTestOneInput, from
   entry through the packet loop to the return, on VNULL's code (BigV's vsegs / vtbl) and the step sym_stepL
   (LinStep: EngY's step plus the linear branch pre-pass).

   vchk is LinDrv.drive8_ok with these substitutions, each recorded where it is used so the report can say exactly
   which unproved piece a checked certificate rests on:
   - the run: sym_stepL vsegs vtbl (drive8: sym_stepX zsegs ztbl);
   - the ghost heap: sizes as terms (Drv6's gs); the proved literal-size site checks are tried first, Drv6's
     pm6 / rn6 / ms6 / mc6 checks after them (code 100+: passes only under Drv6);
   - a memcpy whose length may be 0 is split (VMcZ, code 101: drive8 has no such case);
   - gotos: ss_covers3L / meas_decL (LinCov) for ss_covers3 / meas_dec; a back edge with k > kI is accepted and
     noted (code 102: drive8's goto needs k = kI, which no body with an allocation can meet);
   - the loop's rank bound: meas_bnd, else LinFM.lin_ub (code 103).
   vchk returns every failure (it does not stop at the first), with the pc, a code, k and a few terms.
   vgen is the (untrusted) generator; it builds the certificate from the same node analysis. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require JoinAU.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngY LinFM LinCov LinExit LinStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LinDrv Drv6Defs BigV.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require PLDefs WireEnt DrvST.
Import ListNotations.
Open Scope Z_scope.

(* ---------- pcs ---------- *)
Definition VL_LOOP : Z := CA_export_LLVMFuzzerTestOneInput_pc8c.   (* packet-loop head *)
Definition VL_SCAN : Z := CA_export_LLVMFuzzerTestOneInput_pc9c.   (* FUZZ_TAG scan head *)
Definition VL_SKIP : Z := CA_export_LLVMFuzzerTestOneInput_p10c8.   (* past the loop (size = 0) *)
Definition VL_N : Z := 2 ^ 30.

(* ---------- the entry: VnPre's vn_first with the payload as ghost block 10 (Big2Loop.b_entry's idea) ----------
   a0 = atom 10 (blk_fact), a1 = atom 11 in [0, 1024].  NOTE: the region is 1024 bytes of input data (the bound),
   not size bytes: a region's bounds are literals, so a block of symbolic size atom 11 cannot be stated; the ghost
   entry is (10, 1024) to match.  This over-approximates the driver's malloc(size) block. *)
Definition vl_in : YP09.region := YP09.mkRegion (Some 10%nat) 0 1024 0 0 [mkChunk 0 (CData 0 0 1024)].
Definition vl_facts0 : facts :=
  mkFacts [(0%nat, mkAF (CEIL_MIN + LIB_STACK) (2 ^ 47 - 1) 4); (11%nat, mkAF 0 1024 0); (10%nat, blk_fact)] [] [].
Definition vl_raw : sstate :=
  mkSST OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PLDefs.HENTRY OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PLDefs.d_regs0 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PLDefs.d_fregs0
    (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PLDefs.w_stack :: vl_in :: firstn 3 zimg ++ [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PLDefs.w_data (SLit 0) (SOff 43 0)]) None vl_facts0.
Definition vl_entry : sstate := with_mem vl_raw (map snd (drv_relayout B (ss_mem vl_raw))).
Definition GS0 : list (nat * sv) := [(10%nat, SLit 1024)].

(* ---------- targets, certificate, failures ---------- *)
Inductive vtarget :=
| VTJ (J : sstate) (kJ : nat) (gsJ : list (nat * sv))
| VTL (P : sstate) (kI : nat) (gsI : list (nat * sv)) (m : meas).
Definition vtpc (t : vtarget) : Z := match t with VTJ J _ _ => ss_pc J | VTL P _ _ _ => ss_pc P end.
Definition vtfz1 (t : vtarget) : list nat := match t with VTJ _ _ _ => [] | VTL _ _ _ m => meas_atoms m end.
Definition vtfz (ts : list vtarget) : list nat := flat_map vtfz1 ts.

Inductive vcert :=
| VLeaf
| VBranch (t f : vcert)
| VPm (c : vcert)
| VFree (c : vcert)
| VFreeNull (c : vcert)
| VRn (c : vcert)
| VMs (c : vcert)
| VMc (c : vcert)
| VMcZ (z nz : vcert)
| VJoin (J : sstate) (kJ : nat) (gsJ : list (nat * sv)) (sub rest : vcert)
| VLoop (m : meas) (mb : nat) (body : vcert)
| VGoto (i : nat) (s : ren)
| VScan (sc : scspec) (exits : list vcert)
| VStub (found endc : vcert).

Record vf := VF { f_code : nat; f_pc : Z; f_k : nat; f_info : list sv }.

Fixpoint gs_eqb (a b : list (nat * sv)) : bool :=
match a, b with
| [], [] => true
| (n, s) :: a', (m, t) :: b' => Nat.eqb n m && sv_eqb s t && gs_eqb a' b'
| _, _ => false
end.
Definition reg (ss : sstate) (i : nat) : sv := nth i (ss_regs ss) (SLit 0).

(* DrvST.mk_sc with the end as a linear term over atoms (DrvST.sv_lin reads only SOff / SLit, so end = in + size
   would become 0) *)
Fixpoint svl (v : sv) : lin :=
  match v with SOff n c => ([n], c) | SLit c => ([], c)
  | SAlu ALU_ADD a b => let '(x, c) := svl a in let '(y, d) := svl b in (x ++ y, c + d) | _ => ([], 0) end.
Definition mk_scL (ss : sstate) (k : nat) : scspec :=
  let S0 := match ext_enterF 10 0 ss with Some s => s | None => BX (SX ss xnil) [] [] [] 0 end in
  let AP := Nat.max (fresh S0) k in
  let rget i := nth i (ss_regs ss) (SLit 0) in
  let DATA := svl (rget 26%nat) in let ENDL := svl (rget 9%nat) in
  let I_regs := map (fun i => if (10 <=? i)%nat && (i <=? 16)%nat then SOff (AP + (i - 10)) 0 else rget i) (seq 0 32) in
  let I_ss := mkSST (ss_pc ss) I_regs (ss_fregs ss) (ss_mem (bss S0)) (ss_resv ss) (ss_facts ss) in
  let INV := BX (SX I_ss (ExtMem.XS [] [(DATA, ([AP], 0)); (([AP], 9), ENDL)])) (bx_d S0) [] [XN 0 ([10%nat], 0) DATA ([AP], 0) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvST.PAT] (AP + 7) in
  SCS 10 INV (BMl ENDL ([AP], 0)) AP 6 100 [(AX_LLVMFuzzerTestOneInput + 0xd1c); (AX_LLVMFuzzerTestOneInput + 0xd10)].

Section v. Context {fx : FPState}.
Definition vstep (ss : sstate) : sres := sym_stepL vsegs vtbl ss.
Fixpoint vrun (fuel : nat) (stop : sstate -> bool) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if stop ss then (ss, RS_running) else
  match vstep ss with
  | SRun ss' => vrun f stop ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.

Variable xs : list Z.          (* extra leaf / node pcs: the scan head (and, in pass 1, the loop head) *)
Variable leafok : nat -> list (nat * sv) -> sstate -> bool.
Definition vstop (ts : list vtarget) (ss : sstate) : bool :=
  stop5 64 ss || existsb (Z.eqb (ss_pc ss)) (xs ++ map vtpc ts).

(* ---------- the call sites: (failures, successor) ---------- *)
Definition pm_site (s1 : sstate) (k : nat) (gs : list (nat * sv)) : list vf * option (sstate * nat * list (nat * sv)) :=
let G := ss_facts s1 in let gb := gbL G gs in let pc := ss_pc s1 in
match pm6_hints s1 k with
| Some (pi, v, hi) =>
  let lit := match v with SLit _ => true | _ => false end in
  let post := Some (pm_some_state s1 pi k, (k + KSTEP)%nat, ((k + 17)%nat, v) :: gs) in
  if lit && pm_check s1 pi k gb && (pi_n pi <=? VL_N) then ([], post)
  else if pm6_check VL_N s1 pi v hi k gb then ([VF 105 pc k [v; SLit hi]], post)
  else ([VF 5 pc k [v; SLit hi]], post)
| None => ([VF 6 pc k [reg s1 12]], None)
end.
Definition rn_site (s1 : sstate) (k : nat) (gs : list (nat * sv)) : list vf * option (sstate * nat * list (nat * sv)) :=
let G := ss_facts s1 in let gb := gbL G gs in let pc := ss_pc s1 in
match rn6_hints s1 k with
| Some (ri, v, hi) =>
  let lit := match v with SLit _ => true | _ => false end in
  let post := Some (rn_state s1 ri k, (k + KSTEP)%nat, ((k + 4)%nat, v) :: gs) in
  if lit && rn_check5 VL_N s1 ri k gb then ([], post)
  else if rn6_check VL_N s1 ri hi k gb then ([VF 110 pc k [v; SLit hi]], post)
  else ([VF 10 pc k [v; SLit hi]], post)
| None => ([VF 11 pc k [reg s1 11]], None)
end.
Definition free_site (s1 : sstate) (k : nat) (gs : list (nat * sv)) : list vf * option (sstate * nat * list (nat * sv)) :=
let G := ss_facts s1 in let gb := gbL G gs in let pc := ss_pc s1 in
match free_hints s1 k with
| Some fi => (if free_check s1 fi k gb then [] else [VF 7 pc k [SOff (fi_kb fi) 0]],
              Some (free_state s1 fi k, (k + KSTEP)%nat, drop_gs (fi_kb fi) gs))
| None => ([VF 8 pc k [reg s1 10]], None)
end.
Definition ms_site (s1 : sstate) (k : nat) (gs : list (nat * sv)) : list vf * option (sstate * nat * list (nat * sv)) :=
let G := ss_facts s1 in let gb := gbL G gs in let pc := ss_pc s1 in
let lit := match ms_hints s1 gb with
  | Some mi => if ms_check s1 mi k gb
               then Some (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) else None
  | None => None end in
match lit with
| Some s2 => ([], Some (s2, (k + KSTEP)%nat, gs))
| None =>
  match ms6_hints s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in
    let post := Some (wpost s1 (m_ra m) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi), (k + KSTEP)%nat, gs) in
    if ms6_check s1 gs m k then ([VF 112 pc k [reg s1 10; reg s1 12]], post) else ([VF 12 pc k [reg s1 10; reg s1 12]], post)
  | None => ([VF 13 pc k [reg s1 10; reg s1 12]], None)
  end
end.
Definition mc_site (s1 : sstate) (k : nat) (gs : list (nat * sv)) : list vf * option (sstate * nat * list (nat * sv)) :=
let G := ss_facts s1 in let gb := gbL G gs in let pc := ss_pc s1 in
let lit := match mc_hints s1 gb with
  | Some ci => if mc_check s1 ci k gb
               then Some (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) else None
  | None => None end in
match lit with
| Some s2 => ([], Some (s2, (k + KSTEP)%nat, gs))
| None =>
  match mc6_hints s1 gs with
  | Some m => let ci := mc6_ci s1 m in
    let post := Some (wpost s1 (c_ra m) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci), (k + KSTEP)%nat, gs) in
    if mc6_check s1 gs m k then ([VF 114 pc k [reg s1 10; reg s1 11; reg s1 12]], post)
    else ([VF 14 pc k [reg s1 10; reg s1 11; reg s1 12]], post)
  | None =>
    let s1' := set_reg s1 11%bv (SOff 10 0) in
    match mc6_hints s1' gs with
    | Some m => let ci := mc6_ci s1' m in
      ([VF 15 pc k [reg s1 10; reg s1 11; reg s1 12]],
       Some (wpost s1 (c_ra m) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1' ci), (k + KSTEP)%nat, gs))
    | None => ([VF 15 pc k [reg s1 10; reg s1 11; reg s1 12]], None)
    end
  end
end.
Definition mc_maybe0 (s1 : sstate) : bool :=
  match rng6 (ss_facts s1) (reg s1 12) with Some (l, h) => (l <=? 0) && (0 <? h) | None => false end.
Definition mcz_states (s1 : sstate) : sstate * sstate :=
  let len := reg s1 12 in
  let s0 := add_cond s1 (mkAC BC_EQ len (SLit 0)) in
  (match vstep s0 with SRun x => x | _ => s0 end, add_cond s1 (mkAC BC_NE len (SLit 0))).

(* the scan as PLIter's unproved stub (only to explore past a refused scan step; code 121): found at 0x7f22c with
   a0 = P, data <= P, P + 9 <= end; or end at 0x7f220 with a0 = a1 = Q, data < Q, Q + 8 = end *)
Definition set_regsV (ss : sstate) (pc : Z) (l : list (nat * sv)) (G : facts) : sstate :=
  mkSST pc (fold_left (fun rs p => sr_set rs (Z_to_bv 5 (Z.of_nat (fst p))) (snd p)) l (ss_regs ss)) (ss_fregs ss) (ss_mem ss) (ss_resv ss) G.
Definition addcV (G : facts) (c : acond) : facts := mkFacts (f_atoms G) (c :: f_conds G) (f_alias G).
Definition addaV (G : facts) (n : nat) (f : afact) : facts := mkFacts ((n, f) :: f_atoms G) (f_conds G) (f_alias G).
Definition junkV (k : nat) : list (nat * sv) := map (fun r => (r, SOff (k + r) 0)) [12; 13; 14; 15; 16]%nat.
Definition ptr_afV : afact := mkAF 4096 (af_hi blk_fact + 1024) 0.
Definition scan_found (ss : sstate) (k : nat) : sstate :=
  let p0 := reg ss 10 in let e := reg ss 9 in let P := (k + 1)%nat in
  set_regsV ss (AX_LLVMFuzzerTestOneInput + 0xd1c) ((10%nat, SOff P 0) :: (11%nat, SLit 0x4741542D5A5A5546) :: junkV k)
    (addcV (addcV (addaV (ss_facts ss) P ptr_afV) (mkAC BC_GEU (SOff P 0) p0)) (mkAC BC_GEU e (SOff P 9))).
Definition scan_end (ss : sstate) (k : nat) : sstate :=
  let p0 := reg ss 10 in let e := reg ss 9 in let Q := (k + 2)%nat in
  set_regsV ss (AX_LLVMFuzzerTestOneInput + 0xd10) ((10%nat, SOff Q 0) :: (11%nat, SOff Q 0) :: junkV k)
    (addcV (addcV (addcV (addaV (ss_facts ss) Q ptr_afV) (mkAC BC_LTU p0 (SOff Q 0))) (mkAC BC_GEU e (SOff Q 8)))
       (mkAC BC_GEU (SOff Q 8) e)).

(* ---------- gotos ---------- *)
Definition vgoto (ts : list vtarget) (i : nat) (s : ren) (s1 : sstate) (k : nat) (gs : list (nat * sv)) : list vf :=
let pc := ss_pc s1 in
match nth_error ts i with
| Some (VTJ J kJ gsJ) =>
  let fz := vtfz (skipn (S i) ts) in
  (if Nat.eqb k kJ then [] else [VF 17 pc k [SLit (Z.of_nat kJ)]]) ++
  (if gs_eqb gs gsJ then [] else [VF 18 pc k (map (fun p => SOff (fst p) 0) gs)]) ++
  (if ss_covers3L (map fst gs ++ map fst (anchored_atoms (ss_facts J)) ++ fz) s J s1 then [] else [VF 19 pc k []]) ++
  (if OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub (anchored_atoms (ss_facts J)) (anchored_atoms (ss_facts s1)) then [] else [VF 20 pc k []])
| Some (VTL P kI gsI m) =>
  let fz := vtfz (skipn (S i) ts) in
  (if Nat.eqb k kI then [] else if Nat.leb kI k then [VF 102 pc k [SLit (Z.of_nat kI)]] else [VF 17 pc k [SLit (Z.of_nat kI)]]) ++
  (if gs_eqb gs gsI then [] else [VF 18 pc k (map (fun p => SOff (fst p) 0) gs)]) ++
  (if ss_covers3L (map fst gs ++ map fst (anchored_atoms (ss_facts P)) ++ fz) s P s1 then [] else [VF 19 pc k []]) ++
  (if OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub (anchored_atoms (ss_facts P)) (anchored_atoms (ss_facts s1)) then [] else [VF 20 pc k []]) ++
  (if meas_dec (ss_facts s1) s m then [] else if meas_decL (ss_facts s1) s m then [] else [VF 21 pc k []])
| None => [VF 16 pc k []]
end.

Definition mbnd (G : facts) (m : meas) (mb : nat) : list vf :=
if meas_bnd G m mb then [] else
match m with
| MDown v => if lin_ub G v (Z.of_nat mb) then [VF 103 0 0 []] else [VF 24 0 0 [v]]
| MUp v _ => [VF 24 0 0 [v]]
end.

(* ---------- the checker ---------- *)
Fixpoint vchk (ts : list vtarget) (c : vcert) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : list vf :=
match c with
| VJoin J kJ gsJ sub rest =>
  (if fz_lt (vtfz ts) kJ then [] else [VF 27 (ss_pc J) kJ []]) ++
  vchk ts rest J kJ gsJ ++ vchk (VTJ J kJ gsJ :: ts) sub ss0 k gs
| VLoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := vrun 1 (fun _ => false) ss in
  let G := ss_facts ss in
  mbnd (ss_facts ss0) m mb ++
  (if fz_lt (meas_atoms m) k then [] else [VF 25 (ss_pc ss) k []]) ++
  (if wr_checkb G DKEEP (gbL G gs) (ss_mem ss) then [] else [VF 1 (ss_pc ss) k []]) ++
  (if anch_eqb G (ss_facts s1) then [] else [VF 2 (ss_pc ss) k []]) ++
  match st with
  | RS_running => vchk (VTL ss0 k gs m :: ts) body s1 k gs
  | _ => [VF 26 (ss_pc ss) k []]
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := vrun FUEL (vstop ts) ss in
let G := ss_facts ss in let pc := ss_pc s1 in
(if wr_checkb G DKEEP (gbL G gs) (ss_mem ss) then [] else [VF 1 (ss_pc ss) k []]) ++
(if anch_eqb G (ss_facts s1) then [] else [VF 2 pc k []]) ++
match st, c with
| RS_stopped (SR_branch bc a b), VBranch t f =>
  vchk ts t (add_cond s1 (mkAC bc a b)) k gs ++ vchk ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, VLeaf => if leafok k gs s1 then [] else [VF 4 pc k [reg s1 10]]
| RS_running, VPm c' =>
  let '(fl, nx) := pm_site s1 k gs in fl ++ match nx with Some (s2, k2, g2) => vchk ts c' s2 k2 g2 | None => [] end
| RS_running, VRn c' =>
  let '(fl, nx) := rn_site s1 k gs in fl ++ match nx with Some (s2, k2, g2) => vchk ts c' s2 k2 g2 | None => [] end
| RS_running, VFree c' =>
  let '(fl, nx) := free_site s1 k gs in fl ++ match nx with Some (s2, k2, g2) => vchk ts c' s2 k2 g2 | None => [] end
| RS_running, VFreeNull c' => if fnull_check s1 then vchk ts c' (fnull_state s1) k gs else [VF 9 pc k []]
| RS_running, VMs c' =>
  let '(fl, nx) := ms_site s1 k gs in fl ++ match nx with Some (s2, k2, g2) => vchk ts c' s2 k2 g2 | None => [] end
| RS_running, VMc c' =>
  let '(fl, nx) := mc_site s1 k gs in fl ++ match nx with Some (s2, k2, g2) => vchk ts c' s2 k2 g2 | None => [] end
| RS_running, VGoto i s => vgoto ts i s s1 k gs
| RS_running, VMcZ z nz =>
  let '(sz, snz) := mcz_states s1 in VF 101 pc k [reg s1 12] :: vchk ts z sz k gs ++ vchk ts nz snz k gs
| RS_running, VStub cf ce =>
  VF 121 pc k [] :: vchk ts cf (scan_found s1 k) (k + KSTEP)%nat gs ++ vchk ts ce (scan_end s1 k) (k + KSTEP)%nat gs
| RS_running, VScan sc cs =>
  match scan_pre sc s1 k (gbL (ss_facts s1) gs) with
  | Some EX =>
    (fix go (cs : list vcert) (EX : list bx) : list vf :=
       match cs, EX with
       | c' :: cs', L :: EX' =>
         match scan_exit sc s1 L with
         | Some L' => (if exit_ok s1 L' then [] else [VF 23 pc k []]) ++ vchk ts c' (exit_state L') (Nat.max k (fresh L')) gs
         | None => [VF 22 pc k []]
         end ++ go cs' EX'
       | [], [] => []
       | _, _ => [VF 22 pc k []]
       end) cs EX
  | None => [VF 21 pc k []]
  end
| RS_ecall, _ => [VF 28 pc k [reg s1 17]]
| RS_stopped _, _ => [VF 29 pc k []]
| _, _ => [VF 3 pc k []]
end
end.

(* ---------- the generator (untrusted) ---------- *)
(* the renaming of P's atoms onto L by anti-unification: a binding whose P side is a bare atom a (not fixed) gives
   a -> its L side; others are reported (P too specific there) *)
Definition first_bind (a : nat) (r : ren) : bool := existsb (fun p => Nat.eqb (fst p) a) r.
Definition ren_by_au (fixed : list nat) (P L : sstate) : ren * list (sv * sv) :=
match JoinAU.au_state 1000000 P L with
| Some (_, s1, s2, _) =>
  fold_left (fun acc p => let '(r, bad) := acc in let '((_, v1), (_, v2)) := p in
    match v1 with
    | SOff a 0 => if existsb (Nat.eqb a) fixed then (r, (v1, v2) :: bad)
                  else if first_bind a r then (r, bad) else ((a, v2) :: r, bad)
    | _ => (r, (v1, v2) :: bad)
    end) (combine s1 s2) ([], [])
| None => ([], [(SLit (-1), SLit (-1))])
end.
Definition tgt_fixed (t : vtarget) : list nat :=
  match t with VTJ J _ gs => map fst gs ++ [0%nat; 10%nat; 11%nat] | VTL P _ gs m => map fst gs ++ [0%nat; 10%nat; 11%nat] end.
Definition tgt_state (t : vtarget) : sstate := match t with VTJ J _ _ => J | VTL P _ _ _ => P end.
Fixpoint find_tgt (pc : Z) (ts : list vtarget) (i : nat) : option nat :=
match ts with [] => None | t :: r => if vtpc t =? pc then Some i else find_tgt pc r (S i) end.

Fixpoint vgen (d : nat) (ts : list vtarget) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : vcert :=
match d with O => VLeaf | S d' =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := vrun FUEL (vstop ts) ss in
  let pc := ss_pc s1 in
  let nxt (r : list vf * option (sstate * nat * list (nat * sv))) (mk : vcert -> vcert) :=
    match snd r with Some (s2, k2, g2) => mk (vgen d' ts s2 k2 g2) | None => mk VLeaf end in
  match st with
  | RS_stopped (SR_branch bc a b) =>
    let st1 := add_cond s1 (mkAC bc a b) in let st0 := add_cond s1 (mkAC (neg_bc bc) a b) in
    let inloop := existsb (fun t => match t with VTL _ _ _ _ => true | _ => false end) ts in
    VBranch (if inloop && lin_unsat (ss_facts st1) then VLeaf else vgen d' ts st1 k gs)
            (if inloop && lin_unsat (ss_facts st0) then VLeaf else vgen d' ts st0 k gs)
  | RS_running =>
    match find_tgt pc ts 0 with
    | Some i => match nth_error ts i with
                | Some t => VGoto i (fst (ren_by_au (tgt_fixed t) (tgt_state t) s1))
                | None => VLeaf end
    | None =>
    if pc =? VL_SCAN then
      let sc := mk_scL s1 k in
      match scan_pre sc s1 k (gbL (ss_facts s1) gs) with
      | Some EX => VScan sc (map (fun L => match scan_exit sc s1 L with
                                          | Some L' => vgen d' ts (exit_state L') (Nat.max k (fresh L')) gs
                                          | None => VLeaf end) EX)
      | None => VStub (vgen d' ts (scan_found s1 k) (k + KSTEP)%nat gs) (vgen d' ts (scan_end s1 k) (k + KSTEP)%nat gs)
      end
    else if pc =? PM_ENTRY then nxt (pm_site s1 k gs) VPm
    else if pc =? REA_PC then nxt (rn_site s1 k gs) VRn
    else if pc =? FREE_PC then
      if fnull_check s1 then VFreeNull (vgen d' ts (fnull_state s1) k gs) else nxt (free_site s1 k gs) VFree
    else if pc =? MEMSET_PC then nxt (ms_site s1 k gs) VMs
    else if pc =? MEMCPY_PC then
      if mc_maybe0 s1 then
        let '(sz, snz) := mcz_states s1 in
        VMcZ (vgen d' ts sz k gs) (vgen d' ts snz k gs)
      else nxt (mc_site s1 k gs) VMc
    else VLeaf
    end
  | _ => VLeaf
  end
end.

(* ---------- reporting ---------- *)
(* the leaves' states (pc, k, gs, state), following the certificate *)
Fixpoint vleaves (ts : list vtarget) (c : vcert) (ss0 : sstate) (k : nat) (gs : list (nat * sv))
  : list (Z * nat * list (nat * sv) * sstate) :=
match c with
| VJoin J kJ gsJ sub rest => vleaves ts rest J kJ gsJ ++ vleaves (VTJ J kJ gsJ :: ts) sub ss0 k gs
| VLoop m mb body =>
  let '(s1, _) := vrun 1 (fun _ => false) (coalesce_ss ss0) in vleaves (VTL ss0 k gs m :: ts) body s1 k gs
| _ =>
  let '(s1, st) := vrun FUEL (vstop ts) (coalesce_ss ss0) in
  let nxt (r : list vf * option (sstate * nat * list (nat * sv))) (c' : vcert) :=
    match snd r with Some (s2, k2, g2) => vleaves ts c' s2 k2 g2 | None => [] end in
  match st, c with
  | RS_stopped (SR_branch bc a b), VBranch t f =>
    vleaves ts t (add_cond s1 (mkAC bc a b)) k gs ++ vleaves ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
  | _, VLeaf => [(ss_pc s1, k, gs, s1)]
  | _, VGoto _ _ => [(ss_pc s1, k, gs, s1)]
  | RS_running, VPm c' => nxt (pm_site s1 k gs) c'
  | RS_running, VRn c' => nxt (rn_site s1 k gs) c'
  | RS_running, VFree c' => nxt (free_site s1 k gs) c'
  | RS_running, VFreeNull c' => vleaves ts c' (fnull_state s1) k gs
  | RS_running, VMcZ z nz => let '(sz, snz) := mcz_states s1 in vleaves ts z sz k gs ++ vleaves ts nz snz k gs
  | RS_running, VStub cf ce => vleaves ts cf (scan_found s1 k) (k + KSTEP)%nat gs ++ vleaves ts ce (scan_end s1 k) (k + KSTEP)%nat gs
  | RS_running, VMs c' => nxt (ms_site s1 k gs) c'
  | RS_running, VMc c' => nxt (mc_site s1 k gs) c'
  | RS_running, VScan sc cs =>
    match scan_pre sc s1 k (gbL (ss_facts s1) gs) with
    | Some EX =>
      (fix go (cs : list vcert) (EX : list bx) : list (Z * nat * list (nat * sv) * sstate) :=
         match cs, EX with
         | c' :: cs', L :: EX' =>
           match scan_exit sc s1 L with Some L' => vleaves ts c' (exit_state L') (Nat.max k (fresh L')) gs | None => [] end
           ++ go cs' EX'
         | _, _ => []
         end) cs EX
    | None => []
    end
  | _, _ => []
  end
end.
End v.

(* shape: nodes, leaves, gotos, branches, pm, free, free(NULL), realloc, memset, memcpy, mcz, scans, joins, loops *)
Definition vadd (a b : list nat) : list nat := map (fun p => (fst p + snd p)%nat) (combine a b).
Definition vone (i : nat) : list nat := map (fun j => if Nat.eqb i j then 1%nat else 0%nat) (seq 0 14).
Fixpoint vshape (c : vcert) : list nat :=
match c with
| VLeaf => vadd (vone 0) (vone 1)
| VBranch t f => vadd (vadd (vone 0) (vone 3)) (vadd (vshape t) (vshape f))
| VPm c' => vadd (vadd (vone 0) (vone 4)) (vshape c')
| VFree c' => vadd (vadd (vone 0) (vone 5)) (vshape c')
| VFreeNull c' => vadd (vadd (vone 0) (vone 6)) (vshape c')
| VRn c' => vadd (vadd (vone 0) (vone 7)) (vshape c')
| VMs c' => vadd (vadd (vone 0) (vone 8)) (vshape c')
| VMc c' => vadd (vadd (vone 0) (vone 9)) (vshape c')
| VMcZ a b => vadd (vadd (vone 0) (vone 10)) (vadd (vshape a) (vshape b))
| VStub a b => vadd (vadd (vone 0) (vone 11)) (vadd (vshape a) (vshape b))
| VScan _ cs => vadd (vadd (vone 0) (vone 11))
    ((fix go (l : list vcert) : list nat := match l with [] => repeat 0%nat 14 | x :: t => vadd (vshape x) (go t) end) cs)
| VJoin _ _ _ s r => vadd (vadd (vone 0) (vone 12)) (vadd (vshape s) (vshape r))
| VLoop _ _ b => vadd (vadd (vone 0) (vone 13)) (vshape b)
| VGoto _ _ => vadd (vone 0) (vone 2)
end.
Fixpoint vallocs (gs : list nat) (c : vcert) : nat :=
match c with
| VLeaf => 0
| VBranch t f | VMcZ t f | VStub t f => Nat.max (vallocs gs t) (vallocs gs f)
| VPm s | VRn s => S (vallocs gs s)
| VFree c' | VFreeNull c' | VMs c' | VMc c' => vallocs gs c'
| VJoin _ _ _ s r => vallocs (vallocs gs r :: gs) s
| VLoop _ mb b => Nat.iter (S mb) (fun x => vallocs (x :: gs) b) 0%nat
| VGoto i _ => nth i gs 0%nat
| VScan _ cs => (fix go (l : list vcert) : nat := match l with [] => 0%nat | x :: t => Nat.max (vallocs gs x) (go t) end) cs
end.

End NativeWorldImage.
