(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import AddrPS DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmtDP ZdStmt2DP ZdStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Import Spec Destination.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct Precision.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

#[local] Abbreviation entry := (@site (request deflate_state)).
Section Mode.
Variable precise : bool.

Definition native :=
  if precise then deflateCopy_stmtP_e rep else deflateCopy_stmtP rep.

Definition pre (s : entry) :=
  let r := regs s in let c := argument s in let i := logical c in
  let d := initial_world s in let st := process s in let LB := blocks s in let LBL := owned s in
  let HA := handles s in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let lo := low s in let ab := aux s in let pv := ptr s in let pd := destination c in
  let z := stream i in let ds := initial i in let errv := err s in
  RHEAP st (LB ++ LBL) m /\ required precise st /\
  lbl_rel (d_blocks d) LBL /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m d /\
  rw_cells psegsS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsS m /\
  stk psegsS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZD_STACK_P <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47 /\
  bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 (fc r) /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZD_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  rep m (bmap (d_blocks d) LBL) HA pv z ds /\
  rw_cells psegsS m pd [CB (Z.to_nat ZSTRM_SIZE) (storage c)] /\ pd mod 8 = 0 /\ 0 < pd /\ rclient_range (LB ++
      LBL) (bv_unsigned sp) pd ZSTRM_SIZE /\
  (pd + ZSTRM_SIZE <= AddrPS.img_lo \/ AddrPS.img_hi <= pd) /\
  pd + ZSTRM_SIZE <= ab /\
  (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b) /\
  (forall a, pd <= a < pd + ZSTRM_SIZE -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a).

Definition clients (s : entry) := rclient_addr (blocks s ++ owned s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := zdiX (destination (argument s)).

Definition post (s : entry) (out : @response (result deflate_state)) :=
  let '(((od, rcv), d'), st', ms') := out in
  let r := regs s in let c := argument s in let i := logical c in
  let d := initial_world s in let st := process s in let LB := blocks s in let LBL := owned s in
  let HA := handles s in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let lo := low s in let ab := aux s in let pv := ptr s in let pd := destination c in
  let z := stream i in let ds := initial i in let errv := err s in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : heap),
    errno_result precise errv (fun returned => exists (nb : list (N * (bptr * Z))) (NL : list block),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
      s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
    /\ frm0 fc' /\ -2^31 <= rcv < 2^31
    /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
    /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
    /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
    /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ after_break precise st' (ps_so st' = ps_so st
    /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
    /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 returned] /\ rauxv_ok m' ab
    /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pd) m m'
    /\ rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv z ds
    /\ match od with
       | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (def_blks dd)
                    /\ rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pd z dd
                    /\ ds_gzhead dd = ds_gzhead ds
                    /\ ds_status dd = ds_status ds /\ ds_wrap dd = ds_wrap ds /\ ds_gzindex dd = ds_gzindex ds
       | None => rcv <> Z_OK /\ nb = [] /\ NL = []
       end)).

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsS) r (Z_to_bv 64 P_DEFLATECOPY)
    (Z_to_bv 64 (destination (argument s))) (Z_to_bv 64 (ptr s)) (x12 r) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post in Post.
  unfold errno_result, after_break in Post.
  destruct precise; cbn beta iota zeta in Post.
  all: Operation.expose_memory Post ms; apply Preserve.preserve; intros a B C W.
  all: match goal with H : PSpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B C W)) end.
Qed.

Definition concrete := Direct.image psegsS start scratch pre post preserve.
Definition layout_for : layout := Project.image logical concrete.
Definition semantics : Agreement.interpreter layout_for :=
  Project.semantics logical concrete (Direct.semantics psegsS start scratch pre post preserve).

End Mode.

Theorem lift_mode precise : native precise -> contract (layout_for precise).
Proof.
  intro H. apply Hooked.lift. intros s (Heap & Brk & Rel & Cells & Err & Aux & Inv & Stack & Floor & Room & Top
      & Bound & Align & Tp & Ra & Fc & Sched & Count & Ticks & Cfg & Ids & Rep & Dst & Dal & Dpos & Client &
      Outside & End & Live & Apart).
  unfold native in H. destruct precise.
  all: eapply H; [exact Heap| ..].
  1: exact Brk.
  all: eassumption.
Qed.

#[local] Infix "&&&:" := conj (at level 80, right associativity).
Theorem lower_mode precise : contract (layout_for precise) -> native precise.
Proof.
  intro H. unfold native. destruct precise; intros until pdj; intro Heap.
  1: intro Brk.
  2: pose proof I as Brk.
  all: intros Rel Cells Err Aux Inv Stack Floor Room Top Bound Align Tp Ra Fc
      Sched Count Ticks Cfg Ids Rep Dst Dal Dpos Client Outside End Live Apart.
  all: Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack d st LB LBL HA rs lo ab pv errv (locate (args ds z) pd pdj))
    (Heap &&&: Brk &&&: Rel &&&: Cells &&&: Err &&&: Aux &&&: Inv &&&: Stack &&&: Floor &&&: Room &&&: Top &&&:
      Bound &&&: Align &&&: Tp &&&: Ra &&&: Fc &&&: Sched &&&: Count &&&: Ticks &&&: Cfg &&&: Ids &&&: Rep &&&:
      Dst &&&: Dal &&&: Dpos &&&: Client &&&: Outside &&&: End &&&: Live &&&: Apart))).
Qed.
End Direct.
