(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import CompressEndStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA StackA RTlsA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

#[local] Abbreviation entry := (@site (request * word) ABase.alayout ABase.ablock).
Definition input (e : entry) := fst (argument e).
Definition pre (e : entry) :=
  let L := arena e in let RNG := range e in let d := initial_world e in
  let s := process e in let LB := blocks e in let LBL := owned e in let FK := frames e in
  let ist := fst (input e) in let errv := snd (argument e) in
  let r := regs e in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let z := snd (input e) in let lo := low e in let pv := ptr e in
  let HA := handles e in let status := fc r in
  ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m (LibRepA.bmapA (d_blocks d) LBL) HA
    pv z ist /\
  AMalloc_iface.AHEAP AI L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m /\ LibRepA.lbl_relA (d_blocks d) LBL /\
  List.NoDup (map fst (d_blocks d)) /\
  mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\ rw_cells psegsAUS m RERRNO_A [C4 errv] /\
  stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + A_d2wStmt.D2W_LO_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\ bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) A_d2wStmt.D2W_STACK_A /\
  tp = Z_to_bv 64 RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  Forall (fun r => In [ABase.AFREE_PC; r]
                      (ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS /\
  pv mod 8 = 0 /\ AddrAUS.img_hi <= pv /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= lo /\
  (exists b, In b (map to_ablock LB ++ FK) /\ ABase.ab_addr b <= pv
             /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= ABase.ab_addr b
                                               + ABase.ab_size b) /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  rng RNG pv A_i2wStmt.ZSTRM_SIZE_A /\ rng RNG (shadow_of pv) (Z.of_nat (nshz pv A_i2wStmt.ZSTRM_SIZE_A)).

Definition clients e := AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
  (map to_ablock (blocks e ++ LibRepA.lremsA (ZcHkStmtA.zc_de_freesA (fst (input e)))
    (d_blocks (initial_world e)) (owned e)) ++ frames e) (bv_unsigned (x2 (regs e))).
Definition writes (e : entry) a :=
  ptr e + AddrAUS.o_z_stream__state <= a < ptr e + AddrAUS.o_z_stream__state + 8.

Definition post (e : entry) (out : @response result) :=
  let '((zr, d'), s', RNG', ms') := out in
  let L := arena e in let RNG := range e in let d := initial_world e in
  let s := process e in let LB := blocks e in let LBL := owned e in let FK := frames e in
  let ist := fst (input e) in let errv := snd (argument e) in
  let r := regs e in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let z := snd (input e) in let lo := low e in let pv := ptr e in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  AFpZone.fpk L RNG RNG' /\
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
       (m' : heap),
  ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
  /\ frm0 fc'
  /\ zr = zret0 z (if ds_status ist =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
  /\ d' = sd_blocks d (LibRepA.bremsA (ZcHkStmtA.zc_de_freesA ist) (d_blocks d))
  /\ AMalloc_iface.AHEAP AI L RNG' (psa_m s')
       (map to_ablock (LB ++ LibRepA.lremsA (ZcHkStmtA.zc_de_freesA ist) (d_blocks d) LBL) ++ FK) m'
  /\ psa_so s' = psa_so s
  /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAUS m' RERRNO_A [C4 errv]
  /\ stk psegsAUS m' lo (bv_unsigned sp)
  /\ stk_shz0 psegsAUS m' (bv_unsigned sp) A_d2wStmt.D2W_STACK_A
  /\ rw_cells psegsAUS m' (pv + AddrAUS.o_z_stream__state) [C8 (Z_to_bv 64 0)]
  /\ (forall a, 0 <= a < 2^64 ->
        AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
          (map to_ablock (LB ++ LibRepA.lremsA (ZcHkStmtA.zc_de_freesA ist) (d_blocks d) LBL) ++ FK)
          (bv_unsigned sp) a ->
        ~ (pv + AddrAUS.o_z_stream__state <= a < pv + AddrAUS.o_z_stream__state + 8) ->
        m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).

Definition start (e : entry) :=
  at_pc (seg_rom psegsAUS) (regs e) (Z_to_bv 64 AddrAUS.f_deflateEnd) (Z_to_bv 64 (ptr e)).
Definition run (s : entry) := execute (B := result) psegsAUS AProto.fstepS RESV s (start s).

Definition scratch (e : entry) := Preserve.footprint (clients e) (writes e).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[zr d] st] rng] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B C W)) end.
Qed.

Definition concrete := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition image : layout := Project.image fst concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics fst concrete (Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve).

Theorem lift : deflateEnd_hkA AI RESV ZcHkStmtA.HKA_ZC req_zc -> contract image.
Proof.
  intros Run. apply Hooked.lift. intros e Valid.
  change (run e (model (input e)) (post e)).
  unfold run, execute, start. rewrite (request_irrelevant _ _ req_fa req_zc).
  unfold deflateEnd_hkA in Run. apply_premises Run Valid.
Qed.

Theorem lower : contract image -> deflateEnd_hkA AI RESV ZcHkStmtA.HKA_ZC req_zc.
Proof.
  intro H. intros until errv.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      let e := constr:(pack L RNG d s LB LBL FK HA rs lo pv ((ds, z), errv)) in
      pose proof (Hooked.lower _ _ H e facts) as R;
      change (run e (model (input e)) (post e)) in R;
      unfold run, execute in R; rewrite (request_irrelevant _ _ req_fa req_zc) in R; exact R)).
Qed.
End Shadow.
