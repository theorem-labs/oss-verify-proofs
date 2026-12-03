(*         (Part D, ZI_SD,           ): updatewindow from the point the window is set (+0x78, a0 = window) to its return,
   memcpy included (F_memcpy.memcpy_spec), as ONE evt lemma over byte lists: [uw_from_win]. The window's bytes and the
   dictionary's are lists; [uw_out] is the result (wsize, whave, wnext, window bytes) as the code computes it, the model's
   UWK on the same data. Built from H_updwinU's pieces. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import H_updwinU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** [src] written over [bs] from offset [o] *)
Definition lblit (bs : list byte) (o : nat) (src : list byte) : list byte :=
  firstn o bs ++ src ++ skipn (o + length src) bs.

Lemma lblit_length : forall bs o src, (o + length src <= length bs)%nat -> length (lblit bs o src) = length bs.
Proof.
  intros bs o src H. unfold lblit. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

(** memcpy with Z-valued registers, zero bytes allowed (ZiCopyWalkULem.memcpy_Z needs n > 0) *)
Lemma memcpy_Z0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sr n : Z) (src junk : list byte),
  0 <= D < 2^64 -> D + n <= 2^64 -> 0 <= Sr < 2^64 -> Sr + n <= 2^64 -> 0 <= n < 2^64 ->
  bytes_at psegs m Sr src -> length src = Z.to_nat n -> rw_cells psegs m D [CB (Z.to_nat n) junk] ->
  (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegs m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' D [CB (Z.to_nat n) src] -> bytes_at psegs m' Sr src ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI K.
  eapply evt_cut.
  { eapply F_memcpy.memcpy_spec with (src := src) (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC & SB).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) in * by lia.
  eapply K; eassumption.
Qed.

(** a byte run cut in three, and glued back *)
Lemma cb_split3 : forall m A (bs : list byte) (o d : nat),
  rw_cells psegs m A [CB (length bs) bs] -> (o + d <= length bs)%nat ->
  rw_cells psegs m A [CB o (firstn o bs)] /\ rw_cells psegs m (A + Z.of_nat o) [CB d (firstn d (skipn o bs))]
  /\ rw_cells psegs m (A + Z.of_nat o + Z.of_nat d) [CB (length bs - o - d) (skipn (o + d) bs)].
Proof.
  intros m A bs o d H L.
  assert (H3 : rw_cells psegs m A ([CB o (firstn o bs)] ++ [CB d (firstn d (skipn o bs))] ++ [CB (length bs - o - d) (skipn (o + d) bs)])).
  { eapply rw_cells_reshape; [exact H| | |].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      assert (E : skipn (o + d) bs = skipn d (skipn o bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite E, (firstn_skipn d (skipn o bs)), firstn_skipn. reflexivity.
    - cbn [cells_size csize app]. lia.
    - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_firstn, length_skipn, length_skipn. repeat split; lia. }
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H3. destruct H3 as [H1 H23].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H23. destruct H23 as [H2 H3].
  cbn [cells_size csize] in H2, H3. split; [exact H1|].
  replace (A + Z.of_nat (o + 0)) with (A + Z.of_nat o) in H2 by lia. split; [exact H2|].
  match type of H3 with rw_cells _ _ ?a _ => replace a with (A + Z.of_nat o + Z.of_nat d) in H3 by lia end. exact H3.
Qed.

Lemma cb_merge3 : forall m A (b1 b2 b3 : list byte),
  rw_cells psegs m A [CB (length b1) b1] -> rw_cells psegs m (A + Z.of_nat (length b1)) [CB (length b2) b2] ->
  rw_cells psegs m (A + Z.of_nat (length b1) + Z.of_nat (length b2)) [CB (length b3) b3] ->
  rw_cells psegs m A [CB (length (b1 ++ b2 ++ b3)) (b1 ++ b2 ++ b3)].
Proof.
  intros m A b1 b2 b3 H1 H2 H3.
  assert (H : rw_cells psegs m A ([CB (length b1) b1] ++ [CB (length b2) b2] ++ [CB (length b3) b3])).
  { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact H1|].
    apply (proj2 (rw_cells_app psegs _ _ _ _)). cbn [cells_size csize]. rewrite !Nat.add_0_r. split; [exact H2|].
    replace (A + Z.of_nat (length b1) + Z.of_nat (length b2)) with (A + Z.of_nat (length b1) + Z.of_nat (length b2)) by lia. exact H3. }
  eapply rw_cells_reshape; [exact H| | |].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize app]. rewrite !length_app. lia.
  - cbn [cells_wf cell_wf]. repeat split.
Qed.

(** updatewindow's result on byte lists, given the window set: (whave, wnext, the window's bytes); wsize becomes
    1 << wbits in every case *)
Definition uw_out (wbits wsize whave wnext copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  let ws := 2 ^ wbits in
  let wh := if wsize =? 0 then 0 else whave in
  let wn := if wsize =? 0 then 0 else wnext in
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

Lemma rw_cells_CB0' : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [CB 0%nat []].
Proof.
  intros m A H. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - unfold bytes_at. cbn. split; [lia|]. split; [lia|]. intros i Hi. lia.
  - unfold wr_at. cbn. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma pow2_wbits : forall w, 0 <= w <= 23 -> 1 <= 2 ^ w <= 8388608.
Proof.
  intros w H. split; [pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)); lia|].
  change 8388608 with (2 ^ 23). apply Z.pow_le_mono_r; lia.
Qed.

(*             (   ): fp_sub ran `intuition lia` over the whole context (every disjunctive hypothesis split: 7.7 s user
   per call); each footprint inclusion needs only the outside-fact plus the facts named at the call (fp_sub_k) *)
Local Ltac fp_sub := unfold sub_fp; let xx := fresh "xx" in let Hxx := fresh "Hxx" in
  intros xx Hxx; cbn [outside] in Hxx |- *; clear - Hxx; intuition lia.
Local Ltac fp_sub2 H1 H2 := unfold sub_fp; let xx := fresh "xx" in let Hxx := fresh "Hxx" in
  intros xx Hxx; cbn [outside] in Hxx |- *; clear - Hxx H1 H2; intuition lia.
Local Ltac fp_sub4 H1 H2 H3 H4 := unfold sub_fp; let xx := fresh "xx" in let Hxx := fresh "Hxx" in
  intros xx Hxx; cbn [outside] in Hxx |- *; clear - Hxx H1 H2 H3 H4; intuition lia.

Section UwRun.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
  (** zlib 1.4: the window block's 4 padding bytes (H_updwinU.uw_cells) *)
  Variable pad : list byte.

  (** [uw_full_run]: +0x138 (copy >= wsize) to the return: the window = the dictionary's last wsize bytes *)
  Lemma uw_full_run : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> uw_frame sp m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegs m (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    0 <= wbits <= 23 -> 0 <= wh < 2^32 -> 0 <= wn < 2^32 -> 2 ^ wbits <= copy < 2^31 -> copy < e -> e <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (W + 2 ^ wbits <= e - copy \/ e <= W) -> (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells wbits (2 ^ wbits) (2 ^ wbits) 0 pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) (skipn (Z.to_nat (copy - 2 ^ wbits)) dcb)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 (2 ^ wbits))
               y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_FULL) fc None m (seg_rom psegs)).
  (*              the original closed lemma takes every Section name (PVA through the old fp_sub's intuition) *)
  Proof using F fc sp lo pv S LO SPH PV SS PVA SA pad.
    intros until y31. intros ST MI FR WC WB DB DL WBR WHR WNR CR EC EL W0 WL WE WS K.
    pose proof (pow2_wbits wbits WBR) as P2. pose proof SS as (S0 & S8 & SH).
    pose proof (rw_cells_bound _ _ _ _ WB) as WBB.
    eapply (uwU_full_call F fc sp pv S PV SS); [lia| lia| lia| lia|]. unfold U_MEMCPY_UW.
    set (k := Z.to_nat (copy - 2 ^ wbits)).
    assert (DB2 : bytes_at psegs m (e - 2 ^ wbits) (skipn k dcb)).
    { rewrite <- (firstn_skipn k dcb) in DB. apply bytes_at_app in DB. destruct DB as [_ DB]. rewrite length_firstn in DB.
      replace (e - copy + Z.of_nat (Nat.min k (length dcb))) with (e - 2 ^ wbits) in DB by (subst k; lia). exact DB. }
    eapply (memcpy_Z0 Q m F fc) with (src := skipn k dcb) (junk := bs);
      [lia| lia| lia| lia| lia| exact DB2| rewrite length_skipn; subst k; lia| exact WB| lia| exact MI|].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 MU1 WM1 MI1 DC1 SC1.
    assert (WC1 : rw_cells psegs m1 (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W))
      by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold uw_cells; cbn; lia]).
    assert (FR1 : uw_frame sp m1 junk x1 x8 x9 x18 x19 x20 x21)
      by (unfold uw_frame in *; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn; lia]).
    assert (ST1 : stk psegs m1 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    eapply (uwU_full_ret F fc sp lo pv S LO PV SS SA); [exact ST1| exact MI1| exact FR1| exact WC1| lia|].
    intros m2 MU2 WM2 MI2 ST2 WC2.
    apply K; [| eapply wmono_trans; eassumption| exact MI2| exact ST2| exact WC2|].
    - eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; fp_sub.
    - eapply rw_cells_transport; [exact DC1| exact MU2| exact WM2| cbn; lia].
  Qed.

  (** [uw_part_done]: +0x84 with copy <= wsize - wnext: ONE memcpy into the window at wnext; wnext += copy (0 at wsize),
      whave += copy below wsize *)
  Lemma uw_part_done : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> uw_frame sp m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegs m (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    0 <= wbits <= 23 -> 0 <= wh <= 2 ^ wbits -> 0 <= wn <= 2 ^ wbits -> 0 <= copy <= 2 ^ wbits - wn -> copy < 2 ^ wbits ->
    copy < e -> e <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) -> (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells wbits (2 ^ wbits) (if wh <? 2 ^ wbits then wh + copy else wh)
                                             (if wn + copy =? 2 ^ wbits then 0 else wn + copy) pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) (lblit bs (Z.to_nat wn) dcb)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 (2 ^ wbits))
               y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_PART) fc None m (seg_rom psegs)).
  (*              the original closed lemma takes every Section name (PVA through the old fp_sub's intuition) *)
  Proof using F fc sp lo pv S LO SPH PV SS PVA SA pad.
    intros until y31. intros ST MI FR WC WB DB DL WBR WHR WNR CR CN EC EL W0 WL WE WS K.
    pose proof (pow2_wbits wbits WBR) as P2. pose proof SS as (S0 & S8 & SH).
    pose proof (rw_cells_bound _ _ _ _ WB) as WBB. cbn [cells_size csize] in WBB.
    assert (BL : length bs = Z.to_nat (2 ^ wbits)) by (destruct WB as [[[BW _] _] _]; exact BW).
    eapply (uwU_part_call F fc sp pv S PV SS pad Q m e copy wbits (2 ^ wbits) wh wn W); [lia| lia| lia| lia| lia| lia| exact WC|].
    unfold U_MEMCPY_UW.
    rewrite (Z.min_r (2 ^ wbits - wn) copy) by lia.
    rewrite <- BL in WB.
    destruct (cb_split3 m W bs (Z.to_nat wn) (Z.to_nat copy) WB ltac:(lia)) as (WA & WMID & WCC).
    rewrite Z2Nat.id in WMID by lia. rewrite !Z2Nat.id in WCC by lia.
    eapply (memcpy_Z0 Q m F fc) with (src := dcb) (junk := firstn (Z.to_nat copy) (skipn (Z.to_nat wn) bs));
      [lia| lia| lia| lia| lia| exact DB| lia| exact WMID| lia| exact MI|].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 MU1 WM1 MI1 DC1 SC1.
    assert (WC1 : rw_cells psegs m1 (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W))
      by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold uw_cells; cbn; lia]).
    assert (FR1 : uw_frame sp m1 junk x1 x8 x9 x18 x19 x20 x21)
      by (unfold uw_frame in *; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn; lia]).
    assert (ST1 : stk psegs m1 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wn) (firstn (Z.to_nat wn) bs)])
      by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| cbn; lia]).
    assert (WCC1 : rw_cells psegs m1 (W + wn + copy) [CB (length bs - Z.to_nat wn - Z.to_nat copy) (skipn (Z.to_nat wn + Z.to_nat copy) bs)])
      by (eapply rw_cells_transport; [exact WCC| exact MU1| exact WM1| cbn; lia]).
    assert (WIN1 : rw_cells psegs m1 W [CB (Z.to_nat (2 ^ wbits)) (lblit bs (Z.to_nat wn) dcb)]).
    { assert (LA : length (firstn (Z.to_nat wn) bs) = Z.to_nat wn) by (rewrite length_firstn; lia).
      assert (LC : length (skipn (Z.to_nat wn + Z.to_nat copy) bs) = (length bs - Z.to_nat wn - Z.to_nat copy)%nat) by (rewrite length_skipn; lia).
      unfold lblit. replace (Z.to_nat wn + length dcb)%nat with (Z.to_nat wn + Z.to_nat copy)%nat by lia.
      replace (Z.to_nat (2 ^ wbits)) with (length (firstn (Z.to_nat wn) bs ++ dcb ++ skipn (Z.to_nat wn + Z.to_nat copy) bs))
        by (rewrite !length_app; lia).
      apply cb_merge3.
      - rewrite LA. exact WA1.
      - rewrite LA. replace (length dcb) with (Z.to_nat copy) by lia. rewrite Z2Nat.id by lia. exact DC1.
      - rewrite LA, LC. replace (W + Z.of_nat (Z.to_nat wn) + Z.of_nat (length dcb)) with (W + wn + copy) by lia. exact WCC1. }
    eapply (uwU_m1_done F fc sp lo pv S LO PV SS SA); [exact ST1| exact MI1| exact FR1| exact WC1| lia| lia| lia| lia|].
    intros m2 z11 z12 z13 MU2 WM2 MI2 ST2 WC2.
    apply K; [| eapply wmono_trans; eassumption| exact MI2| exact ST2| exact WC2|].
    - eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; fp_sub2 WNR CR.
    - eapply rw_cells_transport; [exact WIN1| exact MU2| exact WM2| cbn; lia].
  Qed.

  (** [uw_part_more]: +0x84 with wsize - wnext < copy (< wsize): the dictionary's first d = wsize - wnext bytes at wnext,
      the remaining copy - d at 0; whave = wsize, wnext = copy - d *)
  Lemma uw_part_more : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> uw_frame sp m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegs m (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    0 <= wbits <= 23 -> 0 <= wh <= 2 ^ wbits -> 0 <= wn <= 2 ^ wbits -> 2 ^ wbits - wn < copy < 2 ^ wbits ->
    copy < e -> e <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (W + 2 ^ wbits <= e - copy \/ e <= W) -> (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells wbits (2 ^ wbits) (2 ^ wbits) (copy - (2 ^ wbits - wn)) pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits))
                              (lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (2 ^ wbits - wn)) dcb)) 0
                                     (skipn (Z.to_nat (2 ^ wbits - wn)) dcb))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 (2 ^ wbits))
               y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_PART) fc None m (seg_rom psegs)).
  (*              the original closed lemma takes every Section name (PVA through the old fp_sub's intuition) *)
  Proof using F fc sp lo pv S LO SPH PV SS PVA SA pad.
    intros until y31. intros ST MI FR WC WB DB DL WBR WHR WNR CR EC EL W0 WL WE WS K.
    pose proof (pow2_wbits wbits WBR) as P2. pose proof SS as (S0 & S8 & SH).
    pose proof (rw_cells_bound _ _ _ _ WB) as WBB. cbn [cells_size csize] in WBB.
    assert (BL : length bs = Z.to_nat (2 ^ wbits)) by (destruct WB as [[[BW _] _] _]; exact BW).
    set (d := 2 ^ wbits - wn) in *. set (c2 := copy - d).
    assert (Ed : d = 2 ^ wbits - wn) by reflexivity. assert (Ec : c2 = copy - d) by reflexivity.
    eapply (uwU_part_call F fc sp pv S PV SS pad Q m e copy wbits (2 ^ wbits) wh wn W); [lia| lia| lia| lia| lia| lia| exact WC|].
    unfold U_MEMCPY_UW. rewrite (Z.min_l (2 ^ wbits - wn) copy) by lia. fold d.
    rewrite <- BL in WB.
    destruct (cb_split3 m W bs (Z.to_nat wn) (Z.to_nat d) WB ltac:(lia)) as (WA & WMID & WCC).
    rewrite Z2Nat.id in WMID by lia. rewrite !Z2Nat.id in WCC by lia.
    pose proof DB as DB0. rewrite <- (firstn_skipn (Z.to_nat d) dcb) in DB0. apply bytes_at_app in DB0. destruct DB0 as [DB1 DB2].
    rewrite length_firstn in DB2. replace (e - copy + Z.of_nat (Nat.min (Z.to_nat d) (length dcb))) with (e - c2) in DB2 by lia.
    eapply (memcpy_Z0 Q m F fc) with (src := firstn (Z.to_nat d) dcb) (junk := firstn (Z.to_nat d) (skipn (Z.to_nat wn) bs));
      [lia| lia| lia| lia| lia| exact DB1| rewrite length_firstn; lia| exact WMID| lia| exact MI|].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 MU1 WM1 MI1 DC1 SC1.
    assert (WC1 : rw_cells psegs m1 (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W))
      by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold uw_cells; cbn; lia]).
    assert (FR1 : uw_frame sp m1 junk x1 x8 x9 x18 x19 x20 x21)
      by (unfold uw_frame in *; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn; lia]).
    assert (ST1 : stk psegs m1 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wn) (firstn (Z.to_nat wn) bs)])
      by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| cbn; lia]).
    assert (WCC1 : rw_cells psegs m1 (W + wn + d) [CB (length bs - Z.to_nat wn - Z.to_nat d) (skipn (Z.to_nat wn + Z.to_nat d) bs)])
      by (eapply rw_cells_transport; [exact WCC| exact MU1| exact WM1| cbn; lia]).
    assert (DB21 : bytes_at psegs m1 (e - c2) (skipn (Z.to_nat d) dcb))
      by (eapply bytes_at_transport; [exact DB2| exact MU1| rewrite length_skipn; cbn; lia]).
    set (src1 := firstn (Z.to_nat d) dcb) in *.
    set (bs1 := lblit bs (Z.to_nat wn) src1).
    assert (LS1 : length src1 = Z.to_nat d) by (subst src1; rewrite length_firstn; lia).
    assert (WIN1 : rw_cells psegs m1 W [CB (length bs1) bs1]).
    { assert (LA : length (firstn (Z.to_nat wn) bs) = Z.to_nat wn) by (rewrite length_firstn; lia).
      assert (LC : length (skipn (Z.to_nat wn + Z.to_nat d) bs) = (length bs - Z.to_nat wn - Z.to_nat d)%nat) by (rewrite length_skipn; lia).
      subst bs1. unfold lblit. rewrite LS1. apply cb_merge3.
      - rewrite LA. exact WA1.
      - rewrite LA, LS1. rewrite Z2Nat.id by lia. exact DC1.
      - rewrite LA, LS1, LC. replace (W + Z.of_nat (Z.to_nat wn) + Z.of_nat (Z.to_nat d)) with (W + wn + d) by lia. exact WCC1. }
    assert (LB1 : length bs1 = Z.to_nat (2 ^ wbits)) by (subst bs1; rewrite lblit_length; lia).
    eapply (uwU_m1_more F fc sp pv S PV SS pad Q m1 wbits (2 ^ wbits) wh wn W copy e); [exact WC1| lia| lia| lia| lia| lia|].
    unfold U_MEMCPY_UW. fold d. fold c2.
    destruct (cb_split3 m1 W bs1 0 (Z.to_nat c2) WIN1 ltac:(lia)) as (WA2 & WMID2 & WCC2).
    cbn [skipn firstn Nat.add] in WMID2, WCC2. rewrite Z.add_0_r in WMID2, WCC2. rewrite Z2Nat.id in WCC2 by lia.
    eapply (memcpy_Z0 Q m1 F fc) with (src := skipn (Z.to_nat d) dcb) (junk := firstn (Z.to_nat c2) bs1);
      [lia| lia| lia| lia| lia| exact DB21| rewrite length_skipn; lia| exact WMID2| lia| exact MI1|].
    intros t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m2 MU2 WM2 MI2 DC2 SC2.
    assert (WC2 : rw_cells psegs m2 (S + 68) (uw_cells wbits (2 ^ wbits) wh wn pad W))
      by (eapply rw_cells_transport; [exact WC1| exact MU2| exact WM2| unfold uw_cells; cbn; lia]).
    assert (FR2 : uw_frame sp m2 junk x1 x8 x9 x18 x19 x20 x21)
      by (unfold uw_frame in *; eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]).
    assert (ST2 : stk psegs m2 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    assert (WCC2' : rw_cells psegs m2 (W + c2) [CB (length bs1 - 0 - Z.to_nat c2) (skipn (Z.to_nat c2) bs1)])
      by (eapply rw_cells_transport; [exact WCC2| exact MU2| exact WM2| cbn; lia]).
    assert (WIN2 : rw_cells psegs m2 W [CB (Z.to_nat (2 ^ wbits)) (lblit bs1 0 (skipn (Z.to_nat d) dcb))]).
    { assert (LS2 : length (skipn (Z.to_nat d) dcb) = Z.to_nat c2) by (rewrite length_skipn; lia).
      unfold lblit at 1. cbn [firstn app Nat.add]. rewrite LS2.
      replace (Z.to_nat (2 ^ wbits)) with (length ([] ++ skipn (Z.to_nat d) dcb ++ skipn (Z.to_nat c2) bs1))
        by (rewrite !length_app, !length_skipn; cbn [length]; lia).
      apply cb_merge3.
      - cbn [length]. apply rw_cells_CB0'. lia.
      - cbn [length]. rewrite LS2. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact DC2.
      - cbn [length firstn]. rewrite LS2, length_skipn.
        replace (W + Z.of_nat (length (firstn 0 bs1)) + Z.of_nat (Z.to_nat c2)) with (W + c2) by (rewrite firstn_O; cbn [length]; lia).
        replace (length bs1 - Z.to_nat c2)%nat with (length bs1 - 0 - Z.to_nat c2)%nat by lia. exact WCC2'. }
    eapply (uwU_m2_ret F fc sp lo pv S LO PV SS SA); [exact ST2| exact MI2| exact FR2| exact WC2| lia| lia|].
    intros m3 MU3 WM3 MI3 ST3 WC3.
    apply K; [| eapply wmono_trans; [eassumption| eapply wmono_trans; eassumption]| exact MI3| exact ST3| exact WC3|].
    - eapply munch_trans; [eapply munch_weaken; [| exact MU1]|]; [fp_sub4 Ed Ec WNR CR|].
      eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]]; fp_sub4 Ed Ec WNR CR.
    - eapply rw_cells_transport; [exact WIN2| exact MU3| exact WM3| cbn; lia].
  Qed.

  (** [uw_from_win]: +0x78 (the window set) to the return, every case: [uw_out] *)
  Lemma uw_from_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext W : Z) (bs dcb junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -64) -> mem_inv psegs m -> uw_frame sp m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegs m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    0 <= wbits <= 23 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    0 <= copy < 2^31 -> copy < e -> e <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) -> (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) ->
    (copy = 0 \/ e <= S + 68 \/ S + 96 <= e - copy) ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (wh' wn' : Z) (bs' : list byte),
       uw_out wbits wsize whave wnext copy bs dcb = (wh', wn', bs') ->
       munch [(S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells wbits (2 ^ wbits) wh' wn' pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) bs'] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12
               y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_WIN) fc None m (seg_rom psegs)).
  (*              the original closed lemma takes every Section name (PVA through the old fp_sub's intuition) *)
  Proof using F fc sp lo pv S LO SPH PV SS PVA SA pad.
    intros until y31. intros ST MI FR WC WB DB DL WBR WSZ WHR WNR CR EC EL W0 WL WE WS DS K.
    pose proof (pow2_wbits wbits WBR) as P2. pose proof SS as (S0 & S8 & SH).
    destruct (Z.eq_dec wsize 0) as [Z0|NZ].
    - subst wsize. assert (whave = 0) by lia. assert (wnext = 0) by lia. subst whave wnext.
      eapply (uwU_win_norm F fc sp pv S SS pad Q m e copy wbits 0 0 W); [lia| lia| lia| lia| exact MI| exact WC|].
      intros m1 MU1 WM1 MI1 WC1.
      assert (WB1 : rw_cells psegs m1 W [CB (Z.to_nat (2 ^ wbits)) bs])
        by (eapply rw_cells_transport; [exact WB| exact MU1| exact WM1| cbn; lia]).
      assert (DB1 : bytes_at psegs m1 (e - copy) dcb)
        by (destruct (Z.eq_dec copy 0) as [C0|C0];
            [destruct dcb as [|b0 dcb']; [split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]]| cbn in DL; lia]
            | eapply bytes_at_transport; [exact DB| exact MU1| rewrite DL; cbn; lia]]).
      assert (FR1 : uw_frame sp m1 junk x1 x8 x9 x18 x19 x20 x21)
        by (unfold uw_frame in *; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn; lia]).
      assert (ST1 : stk psegs m1 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
      split.
      + intros FC. eapply uw_full_run; [exact ST1| exact MI1| exact FR1| exact WC1| exact WB1| exact DB1| exact DL| lia| lia| lia| lia
                                        | lia| lia| lia| lia| clear - WE FC P2 CR; lia| exact WS|].
        intros m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU2 WM2 MI2 ST2 WC2 WB2.
        eapply K; [| | eapply wmono_trans; eassumption| exact MI2| exact ST2| exact WC2| exact WB2].
        * unfold uw_out. rewrite Z.eqb_refl. replace (2 ^ wbits <=? copy) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
        * eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2]. fp_sub.
      + intros PC. eapply uw_part_done; [exact ST1| exact MI1| exact FR1| exact WC1| exact WB1| exact DB1| exact DL| lia| lia| lia| lia| lia
                                         | lia| lia| lia| lia| exact WE| exact WS|].
        intros m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU2 WM2 MI2 ST2 WC2 WB2.
        eapply K; [| | eapply wmono_trans; eassumption| exact MI2| exact ST2| exact WC2| exact WB2].
        * unfold uw_out. rewrite Z.eqb_refl. replace (2 ^ wbits <=? copy) with false by (symmetry; apply Z.leb_gt; lia).
          replace (copy <=? 2 ^ wbits - 0) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
        * eapply munch_trans; [eapply munch_weaken; [| exact MU1]| exact MU2]. fp_sub.
    - assert (EW : wsize = 2 ^ wbits) by lia. subst wsize.
      destruct (Z_le_gt_dec (2 ^ wbits) copy) as [FC|PC].
      + eapply (uwU_win_full F fc sp pv S PV SS pad Q m e copy wbits (2 ^ wbits) whave wnext W); [lia| lia| exact WC|].
        eapply uw_full_run; [exact ST| exact MI| exact FR| exact WC| exact WB| exact DB| exact DL| lia| lia| lia| lia
                             | lia| lia| lia| lia| clear - WE FC P2 CR; lia| exact WS|].
        intros m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU2 WM2 MI2 ST2 WC2 WB2.
        eapply K; [| exact MU2| exact WM2| exact MI2| exact ST2| exact WC2| exact WB2].
        unfold uw_out. replace (2 ^ wbits =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (2 ^ wbits <=? copy) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
      + eapply (uwU_win_part F fc sp pv S PV SS pad Q m e copy wbits (2 ^ wbits) whave wnext W); [lia| lia| exact WC|].
        destruct (Z_le_gt_dec copy (2 ^ wbits - wnext)) as [DN|MR].
        * eapply uw_part_done; [exact ST| exact MI| exact FR| exact WC| exact WB| exact DB| exact DL| lia| lia| lia| lia| lia
                                | lia| lia| lia| lia| exact WE| exact WS|].
          intros m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU2 WM2 MI2 ST2 WC2 WB2.
          eapply K; [| exact MU2| exact WM2| exact MI2| exact ST2| exact WC2| exact WB2].
          unfold uw_out. replace (2 ^ wbits =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          replace (2 ^ wbits <=? copy) with false by (symmetry; apply Z.leb_gt; lia).
          replace (copy <=? 2 ^ wbits - wnext) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
        * eapply uw_part_more; [exact ST| exact MI| exact FR| exact WC| exact WB| exact DB| exact DL| lia| lia| lia| lia
                                | lia| lia| lia| lia| clear - WE MR P2 CR WNR; lia| exact WS|].
          intros m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU2 WM2 MI2 ST2 WC2 WB2.
          eapply K; [| exact MU2| exact WM2| exact MI2| exact ST2| exact WC2| exact WB2].
          unfold uw_out. replace (2 ^ wbits =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          replace (2 ^ wbits <=? copy) with false by (symmetry; apply Z.leb_gt; lia).
          replace (copy <=? 2 ^ wbits - wnext) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.
End UwRun.
