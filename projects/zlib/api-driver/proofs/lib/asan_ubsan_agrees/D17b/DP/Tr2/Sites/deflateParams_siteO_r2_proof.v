(*                      (        R3, R7,    ,    ,    ,    ,    ,    ,     b; claim                           , for       ;
                's order       ): the PROOF of the site                                        (         ) at the concrete
   representation LibRepP.librepP / hpP. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateParams_siteO_r2_proof.
   ROUTE: the 11-15 arm 4 text w2 D17b/DP/Sp/P_dparams.v l.821-980 (the call of deflateParams from the inlined arm at
   sp = SPF): the slot (Tr2/Sp/PA_defslotO.def_slot_lowO), the table (LibRepP.lux_trep), the slot's header facts
   (LibRepP.lux_slot_ok), the call law ZdStmt2DP.zd2_params, the block fact after the call (11-15 BlkApi.blk_params_pm, here
   the R3 site sites/blk_params_pm_r2), the scratch layer after the call (scratch_ok_out4), the re-file
   Tr2/Sp/PA_refileOG.refile_def_outG at the SAME n.
   THE CORE carries the two premises the lead ruled missing from the site's first text (   ): `0 <= sout < 2^64` (      ) and
   `Z.land hnv DEF_USED <> 0` (the 11-15 n was hn | DEF_USED, P_dparams.v l.688, and the re-file's DEF step l.975-978 needs
   it); the site's revision 3 (9f5addea) states both, in the same places, and [deflateParams_siteO_r2_proof] is the core.
   SECTION HYPOTHESES = the 11-15 Section Arm4O laws this step uses, by name (P_dparams.v): srep_def_frame :297,
   srep_inf_frame :299, srep_def_map :301, srep_inf_map :303, trep_frame :305, trep_fp :307, ZD2 :314 (    b),
   SREP_DEF_RDI_P :320, SREP_DEF_R4Z_P :333, TREP_BYX_P :338; and the R3 site blk_params_pm_r2 (11-15 BlkApi.blk_params_pm,
   cited at l.932; its module cannot build on r2 yet). Local pure lemmas (RULING    ) name their 11-15 source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU ZdHdrpApiU ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU A4_bk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_model PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_infO_lib.   (* rw_cells_nil17, rw_cells_C8_eqO *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_refileOG PA_defslotO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2 LibRepCurDef_r2 blk_params_pm_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import deflateParams_siteO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** local pure lemmas (RULING    ; 11-15 D17b/DP/Sp/P_dparams.v)     *)
(* ===================================================================== *)
(** 11-15 P_dparams.v:134: a scratch-tail block is apart from a library stream's z_stream and blocks *)
Lemma strm_scr_apart4 {rc : runConstT} : forall st (LB LA LBL : list block) m (L : N -> option block) ids sblk pv bt,
  RHEAP st (LB ++ LA ++ LBL) m -> In sblk (lib_arena LA) -> pv = blk_addr sblk + 16 -> 16 + 112 <= blk_size sblk ->
  (forall b blk, In b ids -> L b = Some blk -> In blk LBL) -> In bt (scr_tail LA) ->
  Forall (fun iv : Z * Z => blk_addr bt + blk_size bt <= fst iv \/ snd iv <= blk_addr bt) ((pv, pv + ZSTRM_SIZE) :: blk_ivls L ids).
Proof.
  intros st LB LA LBL m L ids sblk pv bt HP Hs EPV SZ HL Hbt.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H2 : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
  assert (APART : forall b0, In b0 (LB ++ LA ++ LBL) -> b0 <> bt ->
                    blk_addr bt + blk_size bt <= blk_addr b0 \/ blk_addr b0 + blk_size b0 <= blk_addr bt).
  { intros b0 Hb0 NE. destruct (bptr_eq_dec (blk_id b0) (blk_id bt)) as [E|NEi].
    - exfalso. apply NE. exact (nodup_map_inj blk_id _ b0 bt ND Hb0 H2 E).
    - pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb0 H2 NEi). lia. }
  constructor.
  - cbn [fst snd]. unfold ZSTRM_SIZE.
    assert (Hs' : In sblk (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
    assert (NE : sblk <> bt) by (intros ->; exact (lib_arena_not_tail st LB LA LBL m bt HP Hs Hbt)).
    destruct (APART sblk Hs' NE); lia.
  - apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E. cbn [fst snd].
    assert (Hblk : In blk LBL) by exact (HL b blk Hb E).
    assert (Hblk' : In blk (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hblk).
    assert (NE : blk <> bt) by (intros ->; exact (lbl_not_tail st LB LA LBL m bt HP Hblk Hbt)).
    destruct (APART blk Hblk' NE); lia.
Qed.

(** 11-15 P_dparams.v:160: sc_out's block is apart from sc_in's and sc_dict's *)
Lemma scr_blocks_apart4 {rc : runConstT} : forall st (LB LA LBL : list block) m LA0 p1 p2 p3 p4 A1 A2 A3 A4,
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
  (A2 + 16400 <= A1 \/ A1 + 8208 <= A2) /\ (A2 + 16400 <= A3 \/ A3 + 32784 <= A2).
Proof.
  intros st LB LA LBL m LA0 p1 p2 p3 p4 A1 A2 A3 A4 HP ELA.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (I1 : In (p1, A1, 8208) (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
  assert (I2 : In (p2, A2, 16400) (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
  assert (I3 : In (p3, A3, 32784) (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
  assert (D12 : blk_id (p2, A2, 16400) <> blk_id (p1, A1, 8208)).
  { intros E. pose proof (nodup_map_inj blk_id _ _ _ ND I2 I1 E) as X. inversion X. }
  assert (D23 : blk_id (p2, A2, 16400) <> blk_id (p3, A3, 32784)).
  { intros E. pose proof (nodup_map_inj blk_id _ _ _ ND I2 I3 E) as X. inversion X. }
  pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I2 I1 D12) as X1. cbn in X1.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I2 I3 D23) as X3. cbn in X3.
  split; lia.
Qed.

(** 11-15 P_dparams.v:180: the scratch layer after a call wrote a prefix of sc_out's payload (bs, then junk, n bytes in all)
    and nothing else of it *)
Lemma scratch_ok_out4 : forall m m' (d : DS) LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n (bs junk : list byte),
  zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true -> zt_win_ok (d_t d) = true ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))] ->
  rw_cells psegs m (A1 + 16) [CB 8192 j1] -> rw_cells psegs m (A2 + 16) [CB 16384 j2] -> rw_cells psegs m (A3 + 16) [CB 32768 j3] ->
  0 <= n <= 16384 -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (PDSL_STATICS + 8) 32 -> disjoint_from W (A1 + 16) 8192 -> disjoint_from W (A3 + 16) 32768 ->
  disjoint_from W (A2 + 16 + n) (16384 - n) ->
  rw_cells psegs m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] -> Z.of_nat (length bs) <= n ->
  scratch_ok m' d (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
Proof.
  intros m m' d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n bs junk T1 T2 T3 T4 SC J1 J2 J3 NR MU WM D1 D2 D3 D4 OUT BL.
  pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat n; Z.to_nat (16384 - n)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (n + (16384 - n)) with 16384 by lia; reflexivity)) as J2s.
  cbn [mk_CB_cells app] in J2s.
  lazymatch type of J2s with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (jh := x1) in J2s; set (jt := x2) in J2s end.
  pose proof (proj1 (rw_cells_app psegs m (A2 + 16) [CB (Z.to_nat n) jh] [CB (Z.to_nat (16384 - n)) jt]) J2s) as [_ J2t].
  cbn [cells_size csize Nat.add] in J2t. replace (A2 + 16 + Z.of_nat (Z.to_nat n + 0)) with (A2 + 16 + n) in J2t by lia.
  assert (J2t' : rw_cells psegs m' (A2 + 16 + n) [CB (Z.to_nat (16384 - n)) jt]).
  { eapply rw_cells_transport; [exact J2t| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact D4. }
  assert (J2n : rw_cells psegs m' (A2 + 16) ([] ++ [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk; CB (Z.to_nat (16384 - n)) jt] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] [CB (Z.to_nat (16384 - n)) jt])).
    split; [exact OUT|]. cbn [cells_size csize Nat.add].
    replace (A2 + 16 + Z.of_nat (length bs + (Z.to_nat (n - Z.of_nat (length bs)) + 0))) with (A2 + 16 + n) by lia. exact J2t'. }
  pose proof (rw_cells_merge psegs m' (A2 + 16) [] _ [] J2n) as J2m. cbn [app cells_size csize cells_bytes cbytes] in J2m.
  (* r2 speed (    ): the size equation proved without cbn on Z.of_nat (11-15 l.204-205 used cbn [Z.of_nat]) *)
  assert (EN : (length bs + (Z.to_nat (n - Z.of_nat (length bs)) + (Z.to_nat (16384 - n) + 0)))%nat = Z.to_nat 16384).
  { apply Nat2Z.inj. rewrite (Z2Nat.id 16384) by lia. rewrite !Nat2Z.inj_add, !Z2Nat.id by lia. change (Z.of_nat 0) with 0. lia. }
  rewrite EN in J2m. clear EN.
  change (Z.to_nat 16384) with 16384%nat in J2m.
  unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
  do 12 eexists. split; [reflexivity|].
  split; [eapply rw_cells_transport; [exact SC| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D1]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D2]|].
  split; [exact J2m|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D3].
Qed.

Section DparSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis ZD2 : zd_lib2DP srep_def trep.
  Hypothesis SREP_DEF_RDI_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_DEF_R4Z_P : forall m L HA pv z ds, srep_def m L HA pv z ds ->
      ZdRdiStmtU.rdi_r4 ds
      /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.
  Hypothesis TREP_BYX_P : forall m t LA HA g, trep m t LA HA ->
      Forall (fun b => 0 <= b < 256) (match GzHeader.gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
  Hypothesis blk_params_pm_r2 : blk_params_pm_r2_stmt.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).

  (** THE CORE: the site's statement with the two     premises (`Z.land hnv DEF_USED <> 0` after the slot,
      `0 <= sout < 2^64` after the cursors) *)
  Theorem deflateParams_siteO_r2_core :
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
           (hnv lvl strat oc sout : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MINVC F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      Z.land hnv DEF_USED <> 0 ->
      rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
      zs_curwR m (nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) ->
      0 <= sout < 2^64 ->
      0 <= oc <= 16384 -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
      ZArmsD.dslp_params_d2 ds lvl strat = false ->
      (ZArmsD.dslp_params_flush ds lvl strat = false
       \/ ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false) ->
      ZArmsD.dslp_params_c1 ds lvl strat = false ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dpar_postO LIB hpP F d st m c slot z ds hnv lvl strat oc sout FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (Z_to_bv 64 lvl) (Z_to_bv 64 strat) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEPARAMS_r2) fc None m (seg_rom psegs)).
  Proof.
    intros F d st m c slot z ds hnv lvl strat oc sout x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MIc DI SLT NTH USED SOC CUR SOR OCR LVR STR ED2 EFL EC1 X1E FRM.
    pose proof MIc as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* r2 speed (    ): every lia below runs on a cleared context (the either-side block facts make lia split) *)
    assert (SPR : 0 <= ac_sp F < 2^64) by (clear - AAB AB47 ALO CE AL; lia).
    assert (SLT' : (N.to_nat slot < 16)%nat) by (clear - SLT; lia).
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nthN slot (pws c) 0 = pv) by reflexivity.
    (* ---- the slot's stream, the table, the laws of the representation at the stream ---- *)
    destruct (PA_defslotO.def_slot_lowO srep_def srep_inf trep tfp F d st m c LA LBL HA slot z ds hnv pv HP LRX SLT NTH PWSL)
      as (SREP & (sblk & _ & INsblk & EPV & SBSZ & SB1 & SB2 & SB4 & SB5) & SIV).
    pose proof (LibRepP.lux_trep LRX) as TR.
    set (L := bmap (d_blocks d) LBL) in *.
    pose proof (SREP_DEF_RDI_P _ _ _ _ _ _ SREP) as RDI.
    destruct (SREP_DEF_R4Z_P _ _ _ _ _ _ SREP) as (R4 & TI & TO & DT).
    assert (BLK : ZdRdiBlkDefU.dsk_blk ds)
      by exact (LibRepP.lux_slot_blk LRX (N.to_nat slot) z ds SLT' ltac:(rewrite <- nthN_nth, NTH; reflexivity)).
    (* ---- the scratch layer: sc_out's block A2; its payload address is sout ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [_ SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC2) as [SOb _]. cbn [cells_size csize Nat.add] in SOb.
    change (Z.of_nat 8) with 8 in SOb.
    replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SOb by lia.
    clear SCC2.
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2) as (W1 & W2 & W3 & W4 & W5). cbn in W1, W2, W3, W4, W5.
    assert (ESO : sout = A2 + 16).
    { pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SOC SOb) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !unsigned_lit in EA by (clear - SOR W1 W4 AH; lia). exact EA. }
    subst sout. clear SOb.
    assert (TL : forall b, In b [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (scr_tail LA)).
    { intros b Hb. unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn. exact Hb. }
    (* the output region: the first oc bytes of sc_out's payload *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; Z.to_nat (16384 - oc)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (oc + (16384 - oc)) with 16384 by lia; reflexivity)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    lazymatch type of J2s with rw_cells _ _ _ (CB _ ?y1 :: CB _ ?y2 :: _) => set (jh := y1) in J2s; set (jt := y2) in J2s end.
    pose proof (proj1 (rw_cells_app psegs m (A2 + 16) [CB (Z.to_nat oc) jh] [CB (Z.to_nat (16384 - oc)) jt]) J2s) as [JO _].
    (* ---- the slot's header facts (ztinv through the library representation) ---- *)
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX SLT') as ZOK.
    rewrite <- nthN_nth, NTH in ZOK. unfold LibRepP.zt_slot_ok in ZOK. cbn [h_p h_n] in ZOK.
    destruct ZOK as (GZ & DH).
    (* ---- the model's call ---- *)
    destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as [ds' zr] eqn:ESP.
    (* ==== deflateParams(strm, level, strategy) at callee level (ZdStmt2DP.deflateParams_stmtP) ==== *)
    unfold wz, P_DEFLATEPARAMS_r2 in *.
    eapply evt_cut.
    { eapply (zd2_params _ _ ZD2 L HA LA (d_t d) m FR fc _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _
                (ac_lo F) pv lvl strat (A2 + 16) oc z ds jh);
        [ exact SREP | exact TR
        | unfold zd_pre; rewrite (unsigned_lit (ac_sp F)) by exact SPR; split; [exact MEMI|]; split; [exact ST|];
          split; [unfold ZD_STACK_P; clear - ALO; lia|]; split; [exact A16|]; split; [exact X1E| exact FRM]
        | unfold stk_apart; rewrite (unsigned_lit (ac_sp F)) by exact SPR; eapply Forall_impl; [| exact SIV];
          intros [l h] (H1 & H2 & _); cbn [fst snd] in H1, H2 |- *; right; clear - H2 CE; lia
        | exact UR
        | exact CE
        | rewrite EPV; clear - SB5 SBSZ; lia
        | exact CUR
        | exact JO
        | clear - OCR; lia
        | clear - W5 OCR; lia
        | clear - W1; lia
        | rewrite (unsigned_lit (ac_sp F)) by exact SPR; right; clear - W4 OCR CE; lia
        | clear - LVR; lia | clear - STR; lia
        | exact EFL
        | exact ED2
        | exact EC1
        | intros a Ha; split;
            [ intros Fs; apply (PA_refileOG.scr_blk_apartG st (ac_lb F) LA LBL m (p2, A2, 16400) sblk a HP ltac:(apply TL; right; left; reflexivity) (or_intror INsblk));
              [unfold fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; clear - Fs EPV SBSZ; lia| cbn; clear - Ha OCR; lia]
            | intros (b0 & blk0 & Hb0 & Hblk0 & R0);
              apply (PA_refileOG.scr_blk_apartG st (ac_lb F) LA LBL m (p2, A2, 16400) blk0 a HP ltac:(apply TL; right; left; reflexivity) (or_introl ltac:(eapply bmap_In; exact Hblk0)) R0);
              cbn; clear - Ha OCR; lia ]
        | rewrite (unsigned_lit (ac_sp F)) by exact SPR; clear - AAB AB47; lia
        | pose proof SIV as SIVh; unfold strm_ivls in SIVh; apply Forall_inv in SIVh; cbn [fst snd] in SIVh; unfold ZSTRM_SIZE in *; clear - SIVh AH; lia
        | clear - W4 OCR AH; lia
        | exact (PA_refileOG.trep_munch_outG srep_def srep_inf trep tfp trep_frame trep_fp F d st m c LA LBL HA slot z ds hnv pv
                   [(A2 + 16 - 1, A2 + 16 + oc)] (ac_lo F) _ HP LRX DI SLT NTH PWSL
                   ltac:(constructor; [exists (p2, A2, 16400); split; [apply TL; right; left; reflexivity| cbn; clear - OCR; lia]| constructor])
                   CE)
        | exact (proj1 DH)
        | intros NZ; destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction| exact (conj N1 (conj N2 XL))] ]. }
    intros msQ POQ. rewrite ESP in POQ. cbv beta iota in POQ.
    destruct POQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fcQ & mQ & -> & FRMQ & RCR & MUQ & WMQ & MIQ & STQ
                     & SREPQ & CURQ & (junk' & OUTQ) & OLEN & OBY & HDRPQ).
    rewrite unsigned_lit in MUQ, STQ by exact SPR.
    clear SB5.
    assert (EBLK : def_blks ds' = def_blks ds)
      by exact (ZArmsDef2.def_blks_of_bk _ _ (A4_bk.params_bk _ _ _ _ _ _ _ ESP)).
    (* ---- the block fact AFTER the call (the R3 site for 11-15 BlkApi.blk_params_pm) ---- *)
    assert (BLKQ : ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (blk_params_pm_r2 (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds z oc lvl strat R4 RDI TI TO DT
                    ltac:(clear - OCR; lia) (proj1 DH)
                    ltac:(intros NZ; destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction| exact (conj N1 (conj N2 XL))])
                    (fun _ => TREP_BYX_P m (d_t d) LA HA (ds_gzhead ds) TR) BLK) as BKQ.
      rewrite ESP in BKQ. exact BKQ. }
    clear GZ.
    (* ---- the scratch layer at mQ: the call wrote a prefix of sc_out's payload ---- *)
    pose proof (scr_blocks_apart4 st (ac_lb F) LA LBL m LA0 p1 p2 p3 p4 A1 A2 A3 A4 HP ELA) as (SB12 & SB23).
    assert (HLB : forall b blk, In b (def_blks ds) -> L b = Some blk -> In blk LBL) by (intros b blk _ E; eapply bmap_In; exact E).
    pose proof (strm_scr_apart4 st (ac_lb F) LA LBL m L (def_blks ds) sblk pv (p1, A1, 8208) HP INsblk EPV SBSZ HLB ltac:(apply TL; right; right; left; reflexivity)) as SA1.
    pose proof (strm_scr_apart4 st (ac_lb F) LA LBL m L (def_blks ds) sblk pv (p2, A2, 16400) HP INsblk EPV SBSZ HLB ltac:(apply TL; right; left; reflexivity)) as SA2.
    pose proof (strm_scr_apart4 st (ac_lb F) LA LBL m L (def_blks ds) sblk pv (p3, A3, 32784) HP INsblk EPV SBSZ HLB ltac:(apply TL; left; reflexivity)) as SA3.
    cbn [blk_addr blk_size fst snd] in SA1, SA2, SA3.
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1) as (Q1a & _ & _ & Q4a & _). cbn in Q1a, Q4a.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3) as (U1a & _ & _ & U4a & _). cbn in U1a, U4a.
    assert (DW : forall A n (Pq : Z * Z -> Prop), Forall Pq (strm_ivls L pv ds) -> (forall iv, Pq iv -> A + n <= fst iv \/ snd iv <= A) ->
                   (A + n <= A2 + 16 \/ A2 + 16 + oc <= A) -> A + n <= ac_lo F ->
                   disjoint_from ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, ac_sp F)]) A n).
    { intros A n Pq FPq FPA FO FS. apply PA_refileOG.disjoint_of_forallG. apply Forall_app. split; [apply Forall_app; split|].
      - eapply Forall_impl; [| exact FPq]. exact FPA.
      - constructor; [cbn [fst snd]; clear - FO; lia| constructor].
      - constructor; [cbn [fst snd]; clear - FS; lia| constructor]. }
    (* the statics block (image) apart from the call's write set *)
    assert (DST : forall k, 0 <= k -> k + 8 <= 88 -> disjoint_from ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, ac_sp F)]) (PDSL_STATICS + 8 + k) 8).
    { intros k K0 K8. apply (DW _ _ _ SIV).
      - intros [l h] (X1 & X2 & X3). cbn [fst snd] in X3 |- *. clear - X3 K0 K8. unfold PDSL_STATICS. lia.
      - clear - W5 OCR K0 K8. unfold PDSL_STATICS. lia.
      - clear - AL CE K0 K8. unfold PDSL_STATICS. lia. }
    assert (DST32 : disjoint_from ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, ac_sp F)]) (PDSL_STATICS + 8) 32).
    { apply (DW _ _ _ SIV).
      - intros [l h] (X1 & X2 & X3). cbn [fst snd] in X3 |- *. clear - X3. unfold PDSL_STATICS. lia.
      - clear - W5 OCR. unfold PDSL_STATICS. lia.
      - clear - AL CE. unfold PDSL_STATICS. lia. }
    assert (SCRQ : scratch_ok mQ d LA).
    { rewrite ELA. eapply (scratch_ok_out4 m mQ d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 _ oc (to_bytes (zr_output zr)) junk');
        [ exact T1 | exact T2 | exact T3 | exact T4 | exact SCC | exact J1 | exact J2 | exact J3 | clear - OCR; lia | exact MUQ | exact WMQ
        | exact DST32
        | apply (DW _ _ _ SA1); [intros [l h] X; cbn [fst snd] in X |- *; clear - X; lia| clear - SB12 OCR; lia| clear - Q4a CE; lia]
        | apply (DW _ _ _ SA3); [intros [l h] X; cbn [fst snd] in X |- *; clear - X; lia| clear - SB23 OCR; lia| clear - U4a CE; lia]
        | apply (DW _ _ _ SA2); [intros [l h] X; cbn [fst snd] in X |- *; clear - X OCR; lia| clear - OCR; lia| clear - W4 CE; lia]
        | replace (length (to_bytes (zr_output zr))) with (length (zr_output zr)) by (unfold to_bytes; rewrite length_map; reflexivity);
          exact OUTQ
        | clear - OLEN; unfold to_bytes; rewrite length_map; unfold zlength in OLEN; lia ]. }
    clear SB12 SB23.
    (* ---- THE RE-FILE after the library call, at the SAME n (the inlined arm's sp and no frame) ---- *)
    pose proof (PA_refileOG.refile_def_outG srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp
                  F d st m mQ c LA LBL HA errv slot z (zr_strm zr) ds ds' hnv pv
                  (strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) [(A2 + 16, A2 + 16 + oc)] (ac_sp F) []
                  AOK V REL WF CH SCR HP LRX AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI SLT NTH PWSL
                  (incl_refl _)
                  ltac:(constructor; [exists (p2, A2, 16400); split; [apply TL; right; left; reflexivity| cbn; clear - OCR; lia]| constructor])
                  ltac:(clear - ALO; lia) (P_infO_lib.rw_cells_nil17 m (ac_sp F) ltac:(clear - SPR; lia)) ltac:(cbn; clear; lia)
                  MUQ WMQ MIQ STQ SREPQ EBLK
                  (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP)
                  ltac:(intros D; apply (A_deffU.dho_used_on _ _ ds ds' D);
                        [ exact USED | exact HDRPQ
                        | exact (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP)
                        | pose proof (ZdHdrpApiU.wr_params_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as WR;
                          rewrite ESP in WR; exact WR ])
                  SCRQ BAND BLKQ) as RF.
    cbv zeta in RF. destruct RF as (MCQ & _ & PRPQ & DIQ & _).
    (* ---- the statics' sc_out cell at mQ; the output's bytes ---- *)
    assert (SOQ : rw_cells psegs mQ (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOC| exact MUQ| exact WMQ|].
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 (A2 + 16))])) with 8.
      replace (PDSL_STATICS + 16) with (PDSL_STATICS + 8 + 8) by (clear; lia). apply DST; clear; lia. }
    assert (OUTB : bytes_at psegs mQ (A2 + 16) (to_bytes (zr_output zr))).
    { pose proof (proj1 (proj1 (rw_cells_app psegs mQ (A2 + 16) [_] [_]) OUTQ)) as O1.
      pose proof (rw_cells_bytes_at _ _ _ _ O1) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    (* ==== the post ==== *)
    apply evt_done. unfold dpar_postO. rewrite ESP. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fcQ, mQ.
    split; [reflexivity|]. split; [exact FRMQ|]. split; [exact RCR|]. split; [exact MCQ|]. split; [exact DIQ|].
    split; [exact CURQ|]. split; [exact OLEN|]. split; [exact OBY|]. split; [exact OUTB|]. split; [exact SOQ| exact PRPQ].
  Qed.

  (** THE SITE (revision 3, md5         ,            the two     premises in the core's places) at the concrete instance *)
  Theorem deflateParams_siteO_r2_proof : deflateParams_siteO_r2_stmt LIB hpP.
  Proof. exact deflateParams_siteO_r2_core. Qed.
End DparSiteProof.
