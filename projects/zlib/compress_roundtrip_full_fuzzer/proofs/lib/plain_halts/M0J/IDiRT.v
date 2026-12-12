(*                           (round B of the 1.4 top, M0J at 1.4): rt14 REPLACE; zlib 1.4's sizeof(deflate_state) is
   5968 (was 5952) and the version string is at         (was        ; rt14 ZL2W/RtM2ZDefs RZ_VERSION).
   Edits: those two constants only. *)
(* unit-d            (the streaming bridge's deflateInit2 arm):           's rt_dinit_spec (ovl/gw ZL2W/RtM2ZDefs.v,
   with its zinit_cells: next_in = 0 and avail_in = 0 in the pre), stated here at the RtEnvLX instance over rzc_spec
   (rt_dinit_specU, word for word but for the instance's names), with               's deflate stream rep
   (ZL2W/RtM0DRep: dsr / dsown, dsr_init), from W5R's deflateInit2_ walk at windowBits 15 / memLevel 8, every level
   -1..9 and strategy 0..4 (rtw W5R/P/Zr_dinitS.deflateInit2_proofRS, Zr_dinitSD.deflateInit2_proofRS_dflt) and the
   model's init at those settings (ZL2/D3Geom.d3_init2).
   NAMED premise, the pre's last conjunct: (wb = 15 \/ wb = -15 \/ wb = 31) /\ ml = 8: zlib, raw and gzip at 15 / 8
   (Z4,             W5R/P Zr_dinitW0 / Zr_dinitSDW0 at -15 and Zr_dinitW2 / Zr_dinitSDW2 at 31; the geometry pin widens
   the rest). The stream rep at every wrap is               's ZL2W/RtM0DRepW.dsr_initW (package       ).
   NEW file (window IZ); this text is a REPLACE row (Z4). *)
(* r2 (unit-d           ,           's adler split,        RtM2ZDefs         ): the stream's last 24 bytes are
   data_type, adler = 0, reserved in the pre (zinit_cellsU j52 jdt jrs); zinit_recast returns them as one cell. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr asan_agrees.Lib.Mem asan_agrees.Lib.Cells asan_agrees.Lib.Step asan_agrees.Lib.FP asan_agrees.Lib.Frame asan_agrees.Lib.Ceiling asan_agrees.Lib.Exec asan_agrees.Lib.Nodes asan_agrees.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Stdio plain_halts.Spec.Prog asan_agrees.Spec.ZApi plain_halts.Spec.ZInst asan_agrees.Spec.Monad asan_agrees.Spec.ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_malloc_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_free_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_tr_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zs_rtz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_m1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinit_tailS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitSD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dmodelW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinit_tailW
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinit_tailW2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitW0
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitSDW0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitW2
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitSDW2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Gz Require Import GzRel GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import RtLoop RtMProg DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.ZL2W.RtImage plain_halts.ZL2W.RtEnvLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtM0DRep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtM0DRepW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.IRep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.IBrEnv
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.IBrRT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.IBiRT.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMSpec.
Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtM0DRep.
Module RDW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtM0DRepW.
Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
Module D3G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.
Module DMW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dmodelW.
Module TW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinit_tailW.
Module TW2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinit_tailW2.
Module DW0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitW0.
Module DSW0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitSDW0.
Module DW2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitW2.
Module DSW2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_dinitSDW2.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** RtM2MemDefs.dset_ok *)
Definition dset_okU (lv wb ml stg : Z) : Prop :=
  -1 <= lv <= 9 /\ 1 <= ml <= 9 /\ 0 <= stg <= 4 /\ (8 <= wb <= 15 \/ -15 <= wb <= -9 \/ 25 <= wb <= 31).

Section Di.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (RMSp.rzc_spec cu u2win).
Variable distk : Z.
Hypothesis DISTK : distk = Z_DEFLATEINIT_STACK.

Local Notation call := (call_contract psegs rt_env rt_frame).

(**           's rt_dinit_spec at this instance; the pre's last conjunct is the NAMED premise *)
Definition rt_dinit_specU : Prop :=
  forall (O : list (RMSp.gptr * Z)) (S lv wb ml stg : Z),
  call Z_DEFLATEINIT2_ distk O (zc_dinit z lv wb ml stg) [(S, S + 112)] (fp_of RMSp.gaddr O)
    (fun r => if fst r =? 0 then O ++ RDR.dsown RMSp.gptr (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       a0 = wz S /\ a1 = wz lv /\ a2 = wz 8 /\ a3 = wz wb /\ a4 = wz ml /\ a5 = wz stg /\ a6 = wz (symaddr (Symbols.Plain.Sec.s_rodata + 0x125)%Z)
       /\ a7 = wz 112 /\ (exists j52 jdt jrs, rw_cells psegs m S (zinit_cellsU j52 jdt jrs))
       /\ bv_unsigned sp <= S /\ S + 112 <= 2 ^ 64
       /\ - 2 ^ 31 <= lv < 2 ^ 31 /\ - 2 ^ 31 <= wb < 2 ^ 31 /\ - 2 ^ 31 <= ml < 2 ^ 31 /\ - 2 ^ 31 <= stg < 2 ^ 31
       /\ dset_okU lv wb ml stg /\ (rt_client c s sp S 112 /\ S mod 8 = 0)
       /\ ((wb = 15 \/ wb = -15 \/ wb = 31) /\ ml = 8))
    (fun r s' m' a0' =>
       a0' = rwintU (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> RDR.dsr RMSp.gptr RMSp.gaddr (snd r) m' S /\ zc_dtin z (snd r) = 0 /\ zc_dtout z (snd r) = 0
                       /\ exists (nin nout aout : Z) (p1 p2 : list byte),
                            rw_cells psegs m' S (zs_pub nin 0 (zc_dtin z (snd r)) nout aout (zc_dtout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** the model's init at zlib 15 / raw -15 / gzip 31, memLevel 8: RT's clean reset at the level's geometry and the
    wrapper's wrap (D3Geom.d3_wrap: 1 / 0 / 2), after M1's five allocations *)
Lemma dinit_prog : forall lv wb st, -1 <= lv <= 9 -> (wb = 15 \/ wb = -15 \/ wb = 31) -> 0 <= st <= 4 ->
  zc_dinit z lv wb 8 st
  = mbind (dalloc_s' 15 8)
      (fun b => mret (0, (Some b, RDR.RDf.deflate_reset (cf_geom_g (D3G.d3_wrap wb) (RCk.zdefl_level lv) 15 8 st) (D3G.d3_wrap wb)))).
Proof.
  intros lv wb st Hl Hw Hs. unfold RMSp.rzc_spec. cbn [zc_dinit]. unfold rt_dinit, RDR.RDf.defl_new.
  rewrite (D3G.d3_init2 lv wb 8 st Hl ltac:(unfold D3G.d3_wb_ok; lia) ltac:(lia) Hs).
  destruct Hw as [ -> | [ -> | -> ] ]; reflexivity.
Qed.

(** W5R's walks at the level's post level (default -1 posts at 6): zlib 15, raw -15, gzip 31 *)
Lemma dinit_w5r : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> deflateInit2_stmtRS lv (RCk.zdefl_level lv) st.
Proof.
  intros lv st Hl Hs. unfold RCk.zdefl_level. destruct (Z.eqb_spec lv (-1)) as [E|E].
  - subst lv. exact (deflateInit2_proofRS_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
                      RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec st Hs).
  - exact (deflateInit2_proofRS rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
             RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec lv st ltac:(lia) Hs).
Qed.

Lemma dinit_w5r0 : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> DW0.deflateInit2_stmtRW0 lv (RCk.zdefl_level lv) st.
Proof.
  intros lv st Hl Hs. unfold RCk.zdefl_level. destruct (Z.eqb_spec lv (-1)) as [E|E].
  - subst lv. exact (DSW0.deflateInit2_proofRW0_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
                      RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec st Hs).
  - exact (DW0.deflateInit2_proofRW0 rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
             RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec lv st ltac:(lia) Hs).
Qed.

Lemma dinit_w5r2 : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> DW2.deflateInit2_stmtRW2 lv (RCk.zdefl_level lv) st.
Proof.
  intros lv st Hl Hs. unfold RCk.zdefl_level. destruct (Z.eqb_spec lv (-1)) as [E|E].
  - subst lv. exact (DSW2.deflateInit2_proofRW2_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
                      RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec st Hs).
  - exact (DW2.deflateInit2_proofRW2 rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
             RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec lv st ltac:(lia) Hs).
Qed.

(** the stream's private zstrm after deflateReset: adler32's 1 at wrap 0 / 1, crc32's 0 at wrap 2 *)
Definition zsGw (w : Z) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zstrm :=
  if w =? 2 then TW2.zsG2 else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_dinit_modelG.zsG.

(** the three walks' posts in one form: W5's deflateInit post at wrap [w] *)
Definition dinit_postU (w lvp st : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (b : dblk') (s' : PState) : machine_state -> Prop :=
  let '((ps, As), (pw, Aw), (pp, Ap), (ph, Ah), (pb, Ab)) := b in
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ exists (G : N -> Z -> Z),
         lx_post_env m m' s s' (blk5_blocks (ps, pw, pp, ph, pb) As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
         /\ a0 = wint Z_OK
         /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ RDR.ZD.DREPq m' (RDR.ZD.mkDL S As Aw Ap Ah Ab 0 0) (DMW.dinitGW_of w G lvp st) (zsGw w)
         /\ RDR.ZR.dlay_ceil (RDR.ZD.mkDL S As Aw Ap Ah Ab 0 0).

Lemma postS_U : forall lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  dinitRS_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postU 1 lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

Lemma postW0_U : forall lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  DW0.dinitRW0_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postU 0 lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

Lemma postW2_U : forall lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  DW2.dinitRW2_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postU 2 lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

(** RtM0DRep's dsr_init at wrap 0 / 1 / 2:               's RtM0DRepW.dsr_initW (      ); W5R's dinitGW_of w is
    MEntryG.dinitG G w 15 8 by conversion, and zsGw w is that state's stream *)

Lemma rwint_wz : forall x, wz x = wint x.
Proof. intros x. unfold wint. symmetry. apply Z_to_bv_mod64. Qed.


End Di.
