(*         (ZD2_P, deflateSetDictionary,           ): the P twin of                    + 0x194 (the stream's input :=
   the dictionary's tail) .. the return, on ZdRepP's srep_at: ZdSetDictRawP.sd_setup with the cursor stores over srep_at
   (ZdSetDictSrP), the E1 body (ZdSetDictP2.sd_body_evt), the epilogue (ZdSetDictRawP.sd_epi_P). Out: sdr_post with
   a0 = Z_OK and srep_at of the model's tail (SetDict6pD.sdf), memory changed only in the stream's intervals and the
   stack below sp. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require FillWin6Ap SetDict6pD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdUpdP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictSrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation sdf := SetDict6pD.sdf.

(** a 4-byte cell holds only its word's low 32 bits *)
Lemma rw_c4_eqm : forall (m : mem) a (v : word) x, bv_unsigned v mod 2 ^ 32 = x mod 2 ^ 32 ->
  rw_cells psegs m a [C4 v] -> rw_cells psegs m a [C4 (Z_to_bv 64 x)].
Proof.
  intros m a v x E ((WF & B) & W). split; [split; [exact WF|] | exact W].
  cbn [cells_bytes cbytes] in B |- *.
  rewrite CellBridge.le4_Z_to_bv. rewrite <- (Z_to_bv_bv_unsigned v) in B. rewrite CellBridge.le4_Z_to_bv in B.
  rewrite (FillWinMem.Z_to_le_bytes_eqm 4 x (bv_unsigned v)); [exact B|].
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). symmetry. exact E.
Qed.

(** ... so as a signed int (the lw the walk does) *)
Lemma c4_signed : forall (m : mem) a (v : word), rw_cells psegs m a [C4 v] ->
  exists ai, -2^31 <= ai < 2^31 /\ rw_cells psegs m a [C4 (Z_to_bv 64 ai)].
Proof.
  intros m a v H. exists ((bv_unsigned v + 2^31) mod 2^32 - 2^31).
  split; [pose proof (Z.mod_pos_bound (bv_unsigned v + 2^31) (2^32) ltac:(lia)); lia|].
  apply (rw_c4_eqm m a v); [| exact H].
  rewrite Zminus_mod_idemp_l. replace (bv_unsigned v + 2 ^ 31 - 2 ^ 31) with (bv_unsigned v) by ring. reflexivity.
Qed.

(** a range whose byte below lies outside a set [P] is apart from an interval inside [P] *)
Lemma fp_disj : forall (P : Z -> Prop) lo hi a n, 0 <= n ->
  (forall x, a - 1 <= x < a + n -> ~ P x) -> (forall x, lo <= x < hi -> P x) -> lo < hi ->
  a + n <= lo \/ hi <= a.
Proof.
  intros P lo hi a n Hn H HP Hlh.
  destruct (Z_le_gt_dec (a + n) lo) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec hi a) as [R|R]; [right; exact R|].
  exfalso. apply (H (Z.max lo (a - 1))); [lia|]. apply HP. lia.
Qed.

Lemma disj_of_apart : forall (W : list (Z * Z)) lo (sp : word) a n,
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) W -> lo <= a -> a + n <= bv_unsigned sp ->
  disjoint_from W a n.
Proof.
  induction W as [|[l h] W IH]; intros lo sp a n HF Ha Hb; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in HF as [H1 H2]. cbn [fst snd] in H1. split; [lia | exact (IH lo sp a n H2 Ha Hb)].
Qed.

Lemma disj_app : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 a n H1 H2; cbn [app disjoint_from] in *; [exact H2|].
  destruct H1 as [H H1]. split; [exact H | exact (IH W2 a n H1 H2)].
Qed.

Section Env.
Context {rc : runConstT}.

(** + 0x140 (zlib 1.4; + 0x194 at 1.3.1, whence the name) with the frame stored ([sp] the caller's; 1.4's frame is
    s6 .. s0, ra), srep_at of the state after the walk's stores ([X1]: wrap 0, lookahead 0, the memory's wrap cell
    0), a0 = strm, a1 = the tail's address [dp'], a2 = its length, s4 = &s->insert *)
Lemma sd_from_194 : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X1 S p gh (dict : list Z) dp' lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word) (w : Z),
  ZdRepP.srep_at m L HA pv z1 X1 S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X1 lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp' -> dp' + zlength dict <= lo ->
  (forall a, dp' - 1 <= a < dp' + zlength dict -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks X1) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp' (Stdio.to_bytes dict) -> Forall (fun x => 0 <= x < 256) dict -> zlength dict < 2^32 ->
  ds_wrap X1 = 0 -> ds_lookahead X1 = 0 ->
  (forall i, 0 <= i < ds_w_size X1 -> 0 <= arr_get (ds_prev X1) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X1 -> 0 <= arr_get (ds_head X1) i < 65536) ->
  -2 <= w <= 2 ->
  let Y := setdict_outer (Z.to_nat (zlength dict + 2)) (fill_window (set_strm X1 (cstrm_of_call (mkZCall dict 0 z1)))) in
  evt psegs
    (ZdSetDictRawP.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo 0
       (ZdStmt2DP.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -64)]) m0
       (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead X1)) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp')
             (Z_to_bv 64 (zlength dict)) a3 a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x140))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X1 S p gh dict dp' lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 w
         SA MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL W0 L0 PB HB WRg Y.
  unfold ZdSetDictRawP.sd_frame in FR.
  pose proof (proj1 ST) as LO0.
  pose proof (zlength_nonneg dict) as DL0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof ZS as ZS0.
  destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (niw & aiw & now & aow & rsw & CNI & CAI & CNO & CAO & CRS)
                   & _ & _ & _ & _ & PV0 & PV8 & PVH).
  destruct (c4_signed m _ aiw CAI) as (ai & AIR & CAI').
  pose proof (ZdUpdP.stk_apart_ranges L pv X1 S p lo sp BL SAP) as (PVS & _).
  (* the dictionary's tail lies apart from the z_stream *)
  assert (DPS : dp' + zlength dict <= pv \/ pv + 112 <= dp').
  { apply (fp_disj (LibRepP.fp_strm pv) pv (pv + 112) dp' (zlength dict) DL0); [| | lia].
    - intros x Hx. exact (proj1 (DFP x Hx)).
    - intros x Hx. unfold LibRepP.fp_strm. exact Hx. }
  assert (LBI : Z.of_nat (length (Stdio.to_bytes dict)) = zlength dict).
  { unfold Stdio.to_bytes. rewrite length_map. reflexivity. }
  (* + 0x194: the cursors *)
  eapply (ZdSetDictRawP.sd_setup _ m F fc ra' gp tp t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932))
            s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6 niw (bv_unsigned sp + -64) S pv dp' (zlength dict) ai
            MI PV0 ltac:(lia) ltac:(lia) AIR CNI CAI').
  intros m1 MI1 MU1 WM1 CNI1 CAI1.
  assert (SA1 : ZdRepP.srep_at m1 L HA pv z1 X1 S p gh).
  { apply (ZdSetDictSrP.srep_zs m m1 L HA pv z1 z1 X1 S p gh pv (pv + 12) SA MU1 WM1 ltac:(lia) ltac:(lia)).
    exact (ZdSetDictSrP.zsrep_cursors m m1 pv S z1 _ _ ZS MU1 WM1 CNI1 CAI1). }
  assert (CUR1 : ZdStmt2DP.zs_cursors m1 pv dp' (zlength dict) (bv_unsigned now) (bv_unsigned aow)).
  { unfold ZdStmt2DP.zs_cursors. rewrite !Z_to_bv_bv_unsigned.
    split; [exact CNI1|]. split; [exact CAI1|].
    split; eapply rw_cells_transport; [exact CNO | exact MU1 | exact WM1 | cbn [disjoint_from cells_size csize]; lia
                                      | exact CAO | exact MU1 | exact WM1 | cbn [disjoint_from cells_size csize]; lia]. }
  assert (BI1 : bytes_at psegs m1 dp' (Stdio.to_bytes dict)).
  { eapply bytes_at_transport; [exact BI | exact MU1 |]. rewrite LBI. cbn [disjoint_from]. split; [lia | exact I]. }
  assert (ST1 : stk psegs m1 lo (bv_unsigned sp + -64)).
  { eapply stk_transport_disjoint; [exact ST | exact MU1 | exact WM1 |]. cbn [disjoint_from]. split; [lia | exact I]. }
  assert (SAP1 : ZdStmt2DP.stk_apart L pv X1 lo (Z_to_bv 64 (bv_unsigned sp + -64 + 64))).
  { replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned. exact SAP. }
  (* + 0x1ac .. + 0x48: the E1 body *)
  eapply evt_cut.
  { exact (ZdSetDictP2.sd_body_evt F fc m1 L HA pv z1 X1 S p gh dict dp' lo (bv_unsigned sp + -64) (bv_unsigned aow)
             (bv_unsigned now) ra' gp tp t0 t1 t2 (Z_to_bv 64 (zlength dict)) a3 a4 a5 a6 a7 niw s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6 ai w SA1 MI1 ST1 ltac:(lia) ATL SAP1 PVI DP0 DPL DFP ltac:(lia) PV63 CUR1 BI1 DB DL W0 L0 PB HB
             WRg). }
  intros ms2 (x1 & t0' & t1' & t2' & a0' & a1' & a2' & a4' & a5' & a6' & a7' & x22 & t3' & t4' & t5' & t6' & m2
              & E2 & MU2 & WM2 & MI2 & ST2 & SA2).
  subst ms2.
  (* the frame and the write set at + 0x4c *)
  assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [| exact MU2 | exact WM2 |].
    - eapply rw_cells_transport; [exact FR | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize].
      split; [lia | exact I].
    - cbn [cells_size csize]. apply disj_app.
      + apply (disj_of_apart _ lo sp); [exact SAP | lia | lia].
      + cbn [disjoint_from]. split; [lia | exact I]. }
  assert (MUA : munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X1 ++ [(lo, bv_unsigned sp + -64)]))
                  m0 m2).
  { apply (munch_trans _ m0 m m2); [exact MU0|]. apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [| exact MU1]. intros x Hx. unfold ZdStmt2DP.strm_ivls in Hx. cbn [app outside] in Hx |- *.
      unfold ZdStmtDP.ZSTRM_SIZE in Hx. split; [lia | exact I].
    - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx. exact (proj2 Hx). }
  exact (ZdSetDictRawP.sd_epi_P _ m0 m2 F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' x1
           (Z_to_bv 64 S) (Z_to_bv 64 ai) a0' a1' a2' a4' a5' a6' a7' niw (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932))
           (Z_to_bv 64 pv) x22
           t3' t4' t5' t6' lo 0 _ SA2 MI2 ST2 ltac:(lia) FR2 MUA
           (wmono_trans psegs m0 m m2 WM0 (wmono_trans psegs m m1 m2 WM1 WM2)) ltac:(lia)).
Qed.

End Env.
