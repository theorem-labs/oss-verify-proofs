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
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr Mem Cells Step FP Frame Ceiling Exec Nodes ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Stdio Prog ZApi ZInst Monad ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RF_malloc_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.MallocP.RF_free_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_tr_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zs_rtz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_m1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinit_tailS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dmodelW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinit_tailW
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinit_tailW2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW0
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSDW0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW2
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSDW2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_agrees.ZL2.DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImage RtEnvLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IRep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IBrEnv
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IBrRT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IBiRT.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep expanded *)
(* kitfix4 alias stage: Module RDW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepW expanded *)
(* kitfix4 alias stage: Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module D3G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D3Geom expanded *)
(* kitfix4 alias stage: Module DMW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dmodelW expanded *)
(* kitfix4 alias stage: Module TW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinit_tailW expanded *)
(* kitfix4 alias stage: Module TW2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinit_tailW2 expanded *)
(* kitfix4 alias stage: Module DW0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW0 expanded *)
(* kitfix4 alias stage: Module DSW0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSDW0 expanded *)
(* kitfix4 alias stage: Module DW2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW2 expanded *)
(* kitfix4 alias stage: Module DSW2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSDW2 expanded *)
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
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Variable distk : Z.
Hypothesis DISTK : distk = Z_DEFLATEINIT_STACK.

Local Notation call := (call_contract psegs rt_env rt_frame).

(**           's rt_dinit_spec at this instance; the pre's last conjunct is the NAMED premise *)
Definition rt_dinit_specU : Prop :=
  forall (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z)) (S lv wb ml stg : Z),
  call Z_DEFLATEINIT2_ distk O (zc_dinit z lv wb ml stg) [(S, S + 112)] (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O)
    (fun r => if fst r =? 0 then O ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dsown OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       a0 = wz S /\ a1 = wz lv /\ a2 = wz 8 /\ a3 = wz wb /\ a4 = wz ml /\ a5 = wz stg /\ a6 = wz 0x103bd
       /\ a7 = wz 112 /\ (exists j52 jdt jrs, rw_cells psegs m S (zinit_cellsU j52 jdt jrs))
       /\ bv_unsigned sp <= S /\ S + 112 <= 2 ^ 64
       /\ - 2 ^ 31 <= lv < 2 ^ 31 /\ - 2 ^ 31 <= wb < 2 ^ 31 /\ - 2 ^ 31 <= ml < 2 ^ 31 /\ - 2 ^ 31 <= stg < 2 ^ 31
       /\ dset_okU lv wb ml stg /\ (rt_client c s sp S 112 /\ S mod 8 = 0)
       /\ ((wb = 15 \/ wb = -15 \/ wb = 31) /\ ml = 8))
    (fun r s' m' a0' =>
       a0' = rwintU (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dsr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (snd r) m' S /\ zc_dtin z (snd r) = 0 /\ zc_dtout z (snd r) = 0
                       /\ exists (nin nout aout : Z) (p1 p2 : list byte),
                            rw_cells psegs m' S (zs_pub nin 0 (zc_dtin z (snd r)) nout aout (zc_dtout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells psegs m' S [CB 112 j])).

(** the model's init at zlib 15 / raw -15 / gzip 31, memLevel 8: RT's clean reset at the level's geometry and the
    wrapper's wrap (D3Geom.d3_wrap: 1 / 0 / 2), after M1's five allocations *)
Lemma dinit_prog : forall lv wb st, -1 <= lv <= 9 -> (wb = 15 \/ wb = -15 \/ wb = 31) -> 0 <= st <= 4 ->
  zc_dinit z lv wb 8 st
  = mbind (dalloc_s' 15 8)
      (fun b => mret (0, (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.RDf.deflate_reset (cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) 15 8 st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap wb)))).
Proof.
  intros lv wb st Hl Hw Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dinit]. unfold rt_dinit, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.RDf.defl_new.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_init2 lv wb 8 st Hl ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wb_ok; lia) ltac:(lia) Hs).
  destruct Hw as [ -> | [ -> | -> ] ]; reflexivity.
Qed.

(** W5R's walks at the level's post level (default -1 posts at 6): zlib 15, raw -15, gzip 31 *)
Lemma dinit_w5r : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> deflateInit2_stmtRS lv (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) st.
Proof.
  intros lv st Hl Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level. destruct (Z.eqb_spec lv (-1)) as [E|E].
  - subst lv. exact (deflateInit2_proofRS_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
                      RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec st Hs).
  - exact (deflateInit2_proofRS rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
             RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec lv st ltac:(lia) Hs).
Qed.

Lemma dinit_w5r0 : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW0.deflateInit2_stmtRW0 lv (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) st.
Proof.
  intros lv st Hl Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level. destruct (Z.eqb_spec lv (-1)) as [E|E].
  - subst lv. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSDW0.deflateInit2_proofRW0_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
                      RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec st Hs).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW0.deflateInit2_proofRW0 rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
             RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec lv st ltac:(lia) Hs).
Qed.

Lemma dinit_w5r2 : forall lv st, -1 <= lv <= 9 -> 0 <= st <= 4 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW2.deflateInit2_stmtRW2 lv (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) st.
Proof.
  intros lv st Hl Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level. destruct (Z.eqb_spec lv (-1)) as [E|E].
  - subst lv. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitSDW2.deflateInit2_proofRW2_dflt rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
                      RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec st Hs).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW2.deflateInit2_proofRW2 rmalloc_spec rfree_spec_proof RHEAP_blocks_nodup_proof
             RHEAP_block_range_proof RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_spec lv st ltac:(lia) Hs).
Qed.

(** the stream's private zstrm after deflateReset: adler32's 1 at wrap 0 / 1, crc32's 0 at wrap 2 *)
Definition zsGw (w : Z) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zstrm :=
  if w =? 2 then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinit_tailW2.zsG2 else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zg_dinit_modelG.zsG.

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
         /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.DREPq m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.mkDL S As Aw Ap Ah Ab 0 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dmodelW.dinitGW_of w G lvp st) (zsGw w)
         /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZR.dlay_ceil (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.mkDL S As Aw Ap Ah Ab 0 0).

Lemma postS_U : forall lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  dinitRS_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postU 1 lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

Lemma postW0_U : forall lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW0.dinitRW0_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postU 0 lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

Lemma postW2_U : forall lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW2.dinitRW2_post lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms' ->
  dinit_postU 2 lvp st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m b s' ms'.
Proof. intros until ms'. destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]]. intros H. exact H. Qed.

(** RtM0DRep's dsr_init at wrap 0 / 1 / 2:               's RtM0DRepW.dsr_initW (      ); W5R's dinitGW_of w is
    MEntryG.dinitG G w 15 8 by conversion, and zsGw w is that state's stream *)
Lemma dsr_init_any : forall (w : Z) (G : N -> Z -> Z) (lv st : Z) (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.dblk) S As Aw Ap Ah Ab (m : mem),
  (w = 0 \/ w = 1 \/ w = 2) -> 0 <= lv <= 9 -> 0 <= st <= 4 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dblk_at OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr b (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.mkDL S As Aw Ap Ah Ab 0 0) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.DREPq m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.mkDL S As Aw Ap Ah Ab 0 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dmodelW.dinitGW_of w G lv st) (zsGw w) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZR.dlay_ceil (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.ZD.mkDL S As Aw Ap Ah Ab 0 0) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dsr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.RDf.deflate_reset (cf_geom_g w lv 15 8 st) w) m S.
Proof.
  intros w G lv st b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hr Hc.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepW.dsr_initW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr G w lv st b S As Aw Ap Ah Ab m); [lia| exact Hl| exact Hs| exact Hb| | exact Hc].
  destruct Hw as [ -> | [ -> | -> ] ]; exact Hr.
Qed.

Lemma rwint_wz : forall x, wz x = wint x.
Proof. intros x. unfold wint. symmetry. apply Z_to_bv_mod64. Qed.

Theorem rt_dinit_br : rt_dinit_specU.
Proof.
  unfold rt_dinit_specU, call_contract.
  intros O S lv wb ml stg.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & -> & -> & -> & -> & -> & -> & -> & (j52 & jdt & jrs & ZI) & SPS & S64 & RLV & RWB & RML & RST & DOK
                   & (CLI & S8) & (EWB & E8)).
  subst ml.
  destruct DOK as (DL & _ & DS & _).
  destruct (env_split0 c s m O sp tp lo ENV) as ((errv & ENV') & LOSPe).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  assert (SIF : strm_in_frame sp S (rc_b c)).
  { apply (strm_frame c s m _ sp lo S HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b Hb. cbn [app]. apply in_or_app. right. exact Hb. }
  destruct (zinit_recast m S j52 jdt jrs ZI) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & j24 & ZS).
  (* the wrapper's walk (zlib 15, raw -15, gzip 31), its post in one form *)
  assert (W5 : implM psegs (dalloc_s' 15 8) s
                 (dinit_postU (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) stg ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s
                    (map rblk O ++ rc_lb c) S 0 0 no ao p1 p2 lo (rc_b c) (rc_canary c) m)
                 (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz lv) (wz 8) (wz wb) (wz 8) (wz stg) (wz 0x103bd) (wz 112)
                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_DEFLATEINIT2_) fc None m (seg_rom psegs))).
  { destruct EWB as [ -> | [ -> | -> ] ].
    - pose proof (dinit_w5r lv stg DL DS) as W. unfold deflateInit2_stmtRS in W.
      specialize (W ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz lv) (wz 8) (wz 15) (wz 8) (wz stg) (wz 0x103bd) (wz 112)
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc m s (map rblk O ++ rc_lb c) S 0 0 ti no ao to p1 p2 jmsg jstate j24 lo (rc_b c) errv (rc_canary c)
                    ENV' ZS SIF ltac:(rewrite <- DISTK; exact LOSP) SP16 FRM eq_refl (rwint_wz lv) eq_refl eq_refl eq_refl
                    eq_refl eq_refl eq_refl).
      eapply implM_mono; [exact W|]. intros r s1' ms1 P. apply postS_U; exact P.
    - pose proof (dinit_w5r0 lv stg DL DS) as W. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW0.deflateInit2_stmtRW0 in W.
      specialize (W ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz lv) (wz 8) (wz (-15)) (wz 8) (wz stg) (wz 0x103bd) (wz 112)
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc m s (map rblk O ++ rc_lb c) S 0 0 ti no ao to p1 p2 jmsg jstate j24 lo (rc_b c) errv (rc_canary c)
                    ENV' ZS SIF ltac:(rewrite <- DISTK; exact LOSP) SP16 FRM eq_refl (rwint_wz lv) eq_refl eq_refl eq_refl
                    eq_refl eq_refl eq_refl).
      eapply implM_mono; [exact W|]. intros r s1' ms1 P. apply postW0_U; exact P.
    - pose proof (dinit_w5r2 lv stg DL DS) as W. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Zr_dinitW2.deflateInit2_stmtRW2 in W.
      specialize (W ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz lv) (wz 8) (wz 31) (wz 8) (wz stg) (wz 0x103bd) (wz 112)
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc m s (map rblk O ++ rc_lb c) S 0 0 ti no ao to p1 p2 jmsg jstate j24 lo (rc_b c) errv (rc_canary c)
                    ENV' ZS SIF ltac:(rewrite <- DISTK; exact LOSP) SP16 FRM eq_refl (rwint_wz lv) eq_refl eq_refl eq_refl
                    eq_refl eq_refl eq_refl).
      eapply implM_mono; [exact W|]. intros r s1' ms1 P. apply postW2_U; exact P. }
  rewrite (dinit_prog lv wb stg DL EWB DS).
  eapply implM_bind; [exact W5|].
  intros b s' ms' POST.
  apply implM_ret. apply evt_done.
  destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]].
  unfold dinit_postU in POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & EMS & POST).
  destruct POST as (G & PENV & EA0 & PUB' & DRQ & DCEIL).
  destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
  set (b := ((ps, As), (pw, Aw), (pp, Ap), (ph, Ah), (pb, Ab)) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.dblk).
  set (t := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.RDf.deflate_reset (cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) 15 8 stg) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap wb)).
  assert (DSR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dsr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (Some b, t) m' S).
  { apply (dsr_init_any (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap wb) G (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) stg b S As Aw Ap Ah Ab m');
      [destruct EWB as [ -> | [ -> | -> ] ]; [right; left| left| right; right]; reflexivity
      |unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level; destruct (Z.eqb_spec lv (-1)); lia| exact DS| | exact DRQ| exact DCEIL].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dblk_at, b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr. cbn [snd dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
    repeat split; reflexivity. }
  unfold gz_post.
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM2|].
  split.
  { cbn [fst snd Z.eqb]. split; [| exact LOSPe]. exists errv2. destruct ENV2 as (HP2 & REST2). split; [| exact REST2].
    eapply RHEAP_perm; [exact HP2|].
    change (blk5_blocks (ps, pw, pp, ph, pb) As Aw Ap Ah Ab)
      with [(pb, Ab, 65536); (ph, Ah, 65536); (pp, Ap, 65536); (pw, Aw, 65536); (ps, As, 5968)].
    rewrite map_app.
    change (map rblk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRep.dsown OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr (Some b, t)))
      with [(ps, As, 5968); (pw, Aw, 65536); (pp, Ap, 65536); (ph, Ah, 65536); (pb, Ab, 65536)].
    apply Permutation_sym. apply perm_mid.
    change [(pb, Ab, 65536); (ph, Ah, 65536); (pp, Ap, 65536); (pw, Aw, 65536); (ps, As, 5968)]
      with (rev [(ps, As, 5968); (pw, Aw, 65536); (pp, Ap, 65536); (ph, Ah, 65536); (pb, Ab, 65536)]).
    apply Permutation_rev. }
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split; [exact NX|].
    destruct HCL as [Hs|[(bb & Hb & Hr)|Hst]];
      [left; exact Hs| right; left; exists bb; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
  split.
  { unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    set (av := bv_unsigned xw) in *.
    destruct (fp_in O av Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk O ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL) as (_ & _ & _ & QC & _).
    unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr in QC, Hr. cbn [blk_addr blk_size fst snd] in QC, Hr.
    rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
    split.
    - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[]]. lia.
    - right. left. exists (rblk ((qb, qa), qn)). split; [exact HqL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta. cbn [fst snd].
  split; [rewrite EA0; reflexivity|].
  split; [lia|].
  assert (ET0 : zc_dtin z (Some b, t) = 0) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rzc_spec, t; cbn [zc_dtin snd]; vm_compute; reflexivity).
  assert (EO0 : zc_dtout z (Some b, t) = 0) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rzc_spec, t; cbn [zc_dtout snd]; vm_compute; reflexivity).
  split.
  { intros _. split; [exact DSR1|]. rewrite ET0, EO0. split; [reflexivity|]. split; [reflexivity|].
    exists 0, no, ao, p1, p2. exact PUB'. }
  destruct DRQ as ((p3 & resv & ZQ) & _).
  pose proof (proj2 (Malloc_ifaceP.rw_cells_app psegs m' S _ _) (conj PUB' ZQ)) as ALL.
  destruct (rw_cells_forget psegs m' _ _ ALL) as (jj & Hj). exists jj. exact Hj.
Qed.

End Di.
