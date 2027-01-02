(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/F_aqcr.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                             md5
                                     paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-ASANADDR:         = the ASan img_hi: fixed (fix 2); REVIEW-DEC: values, kept: 1048576 (the node region's length), 65536 (a 64 KiB length; its image-low uses are AddrAU.img_lo, fix 3), 262144 / 262143 (the 2^18 mapping granularity and its mask).
   Hand fixes: (1) FrameShA (not ported to AU) re-pointed to the placed AU                , AU's     home of the same shad_div: 1 Require, 6 qualified uses; (2) the ASan img_hi decimal         (AIMG_HI unfolded; AU's img_hi differs) -> AddrAU.img_hi, 2 places (statement premises included: a VALUE fix, the image bound on AU).
   EDITION 2 (speed only; supersedes my         ): the two `amo_stepA AMO8.` sentences (lr.d / sc.d; 2.017 s u at vs1's
   load) are written as a text-local amo_stepA_open (AKit's amo_stepA word for word, its solve_accs slot left open) +
   `1: solve_accs.` (                    open-split an engine wrapper before an ENGINE row).
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(* reloc14 9e134389700adab83c583089880adc03 *)
(* mmap-port (the reuse walks,          ; r6,          ): W5p, QuarantineCallback::Recycle on a primary chunk,
   against ARecycleS.qcrp_stmtA (r6: lcd_retB in the continuation, passed through from W6), with W6 (lcd_stmtA) as
   the tail call's contract. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit F_apoison.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS F_aensure F_aalloc3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.   (*               (   , as ARefillP): shad_div, which 11-15 took from ARepFrame *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*                addr! in the cut lemmas *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*               (    (2), proof only): lia without the context's disjunctions and mod / div facts, else plain lia (the
   same assertion; used only inside `by` proofs, so the proof state after each sentence is unchanged) *)
Local Ltac lia_lean :=
  first [ (repeat match goal with
                  | H : _ \/ _ |- _ => clear H
                  | H : context [Z.modulo] |- _ => clear H
                  | H : context [Z.div] |- _ => clear H
                  end); lia
        | lia ].

(*           (helper for              's ENGINE rows, its OK                                              ; proof only):
   post_call composes every caller munch fact through the callee's footprint by `sub_fp W Wq`, which Lib/Tac proves by
   `unfold sub_fp; cbn [outside]; intros; slia`: lia over the negated ranges of a free x, 11.0 s u at PoisonShadow's call
   (the other seven transports there: 0.02 s each; slia-trace       src/seg/PrbAqcr3.v). The same fact follows from one
   range inclusion per callee interval, with no x and no negation: sub_fp_of_inside. *)
Lemma sub_fp_of_inside : forall (W W' : list ivl),
  Forall (fun iv => inside W' (fst iv) (snd iv - fst iv)) W -> sub_fp W W'.
Proof.
  intros W W' H x Hx. induction H as [|[lo hi] W Hin _ IH]; cbn; [exact I|].
  split; [| exact IH]. intros Hr. cbn [fst snd] in Hin.
  exact (inside_not_outside W' lo (hi - lo) x Hin ltac:(lia) Hx).
Qed.
(*               open split (                    open-split an engine wrapper once before an ENGINE row): AKit's
   amo_stepA word for word, but its third slot (solve_accs) left open, so `amo_stepA_open AMO. 1: solve_accs.` is
   amo_stepA AMO as two sentences (the access goal comes before the continuation, as in amo_stepA). *)
Local Ltac amo_stepA_open AMO :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with Some ?w =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (?i, ?sz) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
        exec_cbv; simp_is_x0; simp_regs; amo_align AMO; exec_cbv; amo_align AMO; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store; reflexivity
      | idtac
      | simp_regs; vnorm_for i; mem_after_store_opt ]
    end end
  end.
(** one interval inside one of the caller's: pick the interval, then two linear lias *)
Local Ltac inside_pick := lazymatch goal with |- _ \/ _ => first [ left; split; lia | right; inside_pick ] end.
(** Lib/Tac's transport_after_call_cc, word for word but for its munch branch: sub_fp_of_inside first, the original
    `intros; slia` as the fallback *)
Local Ltac transport_after_call_cc segs m m' MU WM CC X B ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lits H (bytes_at_transport_lit segs m m' X B A2 bs2 CC) B A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_transport_sb segs m m' X B) (bytes_at_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (rw_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_transport_sb segs m m' X B) (rw_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (ro_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_transport_sb segs m m' X B) (ro_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_transport_sb segs m m' X B) (u8arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u32arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_transport_sb segs m m' X B) (u32arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u64arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_transport_sb segs m m' X B) (u64arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8ro_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_transport_sb segs m m' X B) (u8ro_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                  [ first [ apply sub_fp_of_inside;
                            repeat (apply Forall_cons; [cbn [fst snd inside]; inside_pick |]); apply Forall_nil
                          | unfold sub_fp; cbn [outside]; intros; slia ]
                  | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Lemma size_pos : forall c, 0 < c -> 0 < size_of_class c.
Proof.
  intros c Hc. unfold size_of_class. destruct (Z.leb_spec c 16); [lia|]. destruct (c =? 31); [lia|].
  assert (S0 : 0 <= Z.shiftr (c - 16) 1) by (apply Z.shiftr_nonneg; lia).
  assert (T0 : 0 < Z.shiftl 512 (Z.shiftr (c - 16) 1)).
  { rewrite Z.shiftl_mul_pow2 by exact S0. pose proof (Z.pow_pos_nonneg 2 _ ltac:(lia) S0). lia. }
  destruct (Z.odd (c - 16)); [| exact T0].
  pose proof (proj2 (Z.shiftr_nonneg (Z.shiftl 512 (Z.shiftr (c - 16) 1)) 1) ltac:(lia)). lia.
Qed.

Lemma v_divuw_lit : forall x y q, 0 <= x < 2^64 -> 0 < y < 2^32 -> (x mod 2^32) / y = q -> 0 <= q < 2^31 ->
  v_divuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 q.
Proof.
  intros x y q Hx Hy Hq HQ. unfold v_divuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite (Z.mod_small x) by lia. rewrite (Z.mod_small y (2 ^ 64)) by lia. rewrite (Z.mod_small y (2 ^ 32)) by lia.
  destruct (Z.eqb_spec y 0); [lia|]. rewrite Hq. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite Z.mod_small; [lia|]. change (Z.of_N 32 - 1) with 31. lia.
Qed.

Section CANSEC1. Context {rc : runConstT}.



Lemma junk_nil0 : forall m A, 0 <= A <= 2^64 -> junk_at m A 0.
Proof.
  intros m A H. exists []. split; [split; [cbn; tauto|]|]; unfold bytes_at, wr_at; cbn; (split; [lia|]; split; [lia|]; intros i Hi; lia).
Qed.

(** AFreeRead.cb_split3_gen, copied (AFreeRead's sections are not needed here) *)
Lemma cb_split3 : forall m A n1 n2 n3 (bs1 bs2 bs3 : list byte),
  length bs1 = n1 -> length bs2 = n2 -> length bs3 = n3 ->
  rw_cells asegs m A [CB (n1 + n2 + n3)%nat (bs1 ++ bs2 ++ bs3)] ->
  rw_cells asegs m A [CB n1 bs1] /\ rw_cells asegs m (A + Z.of_nat n1) [CB n2 bs2] /\ rw_cells asegs m (A + Z.of_nat n1 + Z.of_nat n2) [CB n3 bs3].
Proof.
  intros m A n1 n2 n3 bs1 bs2 bs3 L1 L2 L3 H.
  pose proof (rw_cells_split_CB asegs m A [] _ _ [] [n1; n2; n3]%nat H ltac:(cbn; lia)) as SP. cbn [app mk_CB_cells] in SP.
  rewrite firstn_app, L1, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in SP by lia.
  rewrite skipn_app, L1, Nat.sub_diag, skipn_O, skipn_all2 in SP by lia. cbn [app] in SP.
  rewrite firstn_app, L2, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in SP by lia.
  rewrite skipn_app, L2, Nat.sub_diag, skipn_O, skipn_all2 in SP by lia. cbn [app] in SP.
  rewrite firstn_all2 in SP by lia.
  change [CB n1 bs1; CB n2 bs2; CB n3 bs3] with ([CB n1 bs1] ++ [CB n2 bs2] ++ [CB n3 bs3]) in SP.
  apply rw_cells_app in SP. destruct SP as [H1 SP]. apply rw_cells_app in SP. destruct SP as [H2 H3].
  cbn [cells_size csize] in H2, H3. rewrite !Nat.add_0_r in H2. rewrite !Nat.add_0_r in H3.
  split; [exact H1|]. split; [exact H2| exact H3].
Qed.

(* the slot's cells cross the frame's stores (MU3: the frame alone) *)
Local Ltac tr3_junk M3 WMx H :=
  let W3 := lazymatch type of M3 with munch ?W _ _ => W end in
  let m0 := lazymatch type of M3 with munch _ ?x _ => x end in
  let mc := lazymatch type of M3 with munch _ _ ?x => x end in
  eapply (junk_frame W3 m0 mc) in H; [| exact M3 | exact WMx | intros _; cbn [disjoint_from]; split; [lia| exact I]].
Local Ltac tr3_c16 M3 WMx H :=
  let W3 := lazymatch type of M3 with munch ?W _ _ => W end in
  let m0 := lazymatch type of M3 with munch _ ?x _ => x end in
  let mc := lazymatch type of M3 with munch _ _ ?x => x end in
  eapply (cells_frame W3 m0 mc) in H;
  [| exact M3 | exact WMx | change (Z.of_nat (cells_size _)) with 16; cbn [disjoint_from]; split; [lia| exact I]].
(* a raw cell list crosses a munch, its separation by [solver] *)
Local Ltac trc M WMx H solver :=
  let mc := lazymatch type of M with munch _ _ ?x => x end in
  let A := lazymatch type of H with rw_cells _ _ ?a _ => a end in
  let cs := lazymatch type of H with rw_cells _ _ _ ?c => c end in
  let H' := fresh H in
  assert (H' : rw_cells asegs mc A cs) by (eapply cells_frame; [exact H| exact M| exact WMx| solver]);
  clear H; rename H' into H.
(* F_adealloc's stats-word load and store *)
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section W5p.
  Hypothesis LCD : ARecycleS.lcd_stmtA.

  (** W5p against ARecycleS r5's qcrp_stmtA (r5 took the premises of mmap-port's FINAL list: the callback object in
      the frame and the footprint, the slot inside its class's mapped user area below the free array, the size a
      nonzero u32) *)
  (**               (    (4), proof only): branch 1 of qcrp_spec, cut out of the theorem at the branch start; the
      statement is the proof state there (Show), the proof the original tactics *)
  Lemma qcrp_branch1 :
      forall (RNG : footprint),
      forall (R : Type),
      forall (k : astate → AM R),
      forall (Q : R → footprint → machine_state → Prop),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (F : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : amem),
      forall (L : alayout),
      forall (st : astate),
      forall (X : aconc),
      forall (b : xbusy),
      forall (rest : list xbusy),
      forall (CBO lo : Z),
      forall (sj : list word),
      forall (CBP : bv_unsigned sp <= CBO),
      forall (RCB : rng RNG CBO 8),
      let c : Z := xb_class b in
      let kk : Z := xb_slot b in
      forall (SLB : (kk + 1) * size_of_class c <= c_mapped_user (get_cls st c)),
      forall (MUB : c_mapped_user (get_cls st c) <= 3758096384),
      let n : Z := xb_n b in
      forall (NB : 0 < n < 2 ^ 32),
      forall (CEIL : ATOP <= lo),
      forall (LO : lo <= bv_unsigned sp - 1184),
      forall (m1 : amem),
      forall (MI : mem_inv asegs m1),
      forall (CB : rw_cells asegs m1 CBO [C8 (Z_to_bv 64 (acache_addr L 0))]),
      forall (QS : xb_st b = BQuar),
      forall (PB : x_busy X ≡ₚ b :: rest),
      forall (KK : 0 <= kk < ndist st c),
      forall (AB : Z),
      forall (EAB : AB = aslot_addr L c kk),
      forall (BM : 16 < rz_size n → rw_cells asegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 (AB + rz_size n - 16))] ∧ junk_at m (AB + 16) (rz_size n - 32)),
      forall (b1 : Z),
      forall (BH : rw_cells asegs m1 (AB + rz_size n - 16) [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 (xb_ctx b))]),
      forall (BJ : junk_at m (AB + rz_size n) (size_of_class c - rz_size n)),
      forall (SA : Z),
      forall (ESA : SA = AB / 8 + ASHOFF),
      forall (SHS : rw_cells asegs m1 SA [Cells.CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) (Some b))]),
      forall (CI : a_cinit st = true),
      forall (CR : 1 <= c < 32),
      forall (ACC : acache_cells L st X m c),
      forall (LCC : Z.of_nat (length (xc_cache (x_cls X c))) = c_count (get_cls st c)),
      forall (MC0 : 0 < max_count st c),
      forall (MCB : c_count (get_cls st c) <= max_count st c),
      forall (STJ : boxed (∃ stj : word, rw_cells asegs m (acache_addr L 0 + 2576) [C8 stj])),
      forall (M3 : F_aensure.m3_cells L m),
      forall (REG : aregion_cells L st m c),
      forall (FA : afreearray L st X m c),
      forall (LFR : Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c)),
      forall (USJ : boxed (u64arr asegs m (al_t L + 2800) sj)),
      forall (LSJ : length sj = 46%nat),
      forall (AZ : azero m (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))),
      forall (SB : Z),
      forall (ESB : SB = al_space_beg L),
      forall (SBE : a_space_beg st = SB),
      forall (MFA1 : 0 <= c_mapped_free_array (get_cls st c) <= K_FREEARR_MAX),
      forall (NFM : 4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c)),
      forall (MFA2 : c_mapped_free_array (get_cls st c) mod K_FREEARR_MAP = 0),
      forall (MFA3 : 4 * (c_num_freed (get_cls st c) + max_count st c / 2) <= K_FREEARR_MAX),
      forall (SP1 : 17594333495296 <= SB),
      forall (SP2 : SB + 137438953472 + 4096 <= ATOP),
      forall (SP3 : SB mod 65536 = 0),
      forall (CX1 : sclr (al_ctx L) 65536),
      forall (CX2 : al_ctx L + 4096 <= ATOP),
      forall (TT1 : sclr (al_t L) 4096),
      forall (TT2 : al_t L + 4096 <= ATOP),
      forall (D1 : boxed (al_ctx L + 4096 <= al_t L ∨ al_t L + 4096 <= al_ctx L)),
      forall (D2 : boxed (al_ctx L + 4096 <= SB ∨ SB + 137438953472 + 4096 <= al_ctx L)),
      forall (D3 : boxed (al_t L + 4096 <= SB ∨ SB + 137438953472 + 4096 <= al_t L)),
      forall (RIMG : rng_aimg RNG),
      forall (RCTX : rng RNG (al_ctx L) 4096),
      forall (RTT : rng RNG (al_t L) 4096),
      forall (RRI : rng RNG (SB + 137438953472 + c * 128) 128),
      forall (RFA : rng RNG (afreearr L c) (c_mapped_free_array (get_cls st c))),
      forall (AIC : AddrAU.img_hi <= al_ctx L),
      forall (TIC : iclr (al_t L) 4096),
      forall (TAL : al_t L mod 4096 = 0),
      forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
      forall (RSL : rng RNG AB (size_of_class c)),
      forall (RSH : rng RNG SA (shlen (size_of_class c))),
      forall (KONT : ∀ (st' : astate) (X' : aconc) (RNG' : footprint) (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), fp_le RNG RNG' → st' = AsanCtrlSt.cache_dealloc_st st c → ARecycleS.lcd_ret L st (ARecycleS.x_busy_set X rest) c kk m st' X' m' → ARecycleS.lcd_retB L RNG' st st' c m' → junk_at m' AB (size_of_class c) → rw_cells asegs m' SA [Cells.CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) None)] → munch ((AB, AB + size_of_class c) :: (SA, SA + shlen (size_of_class c)) :: ARecycleS.lcd_W L c sp ARecycleS.QCR_STK) m m' → wmono asegs m m' → mem_inv asegs m' → stk asegs m' lo (bv_unsigned sp) → F_aensure.m3_cells L m' → implS asegs RNG' (aembed ATOP (k st')) (epostF Q) (MS (mkR ra sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))),
      forall (B1R : 0 <= b1 < 256),
      forall (PCc : poison_cells m),
      forall (TIc : rw_cells asegs m1 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
      forall (TKc : rw_cells asegs m1 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
      forall (T88 : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
      forall (TSD : rw_cells asegs m1 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 (al_ctx L))]),
      forall (CTc : boxed (rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])),
      forall (ISB : rw_cells asegs m1 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 SB)]),
      forall (ISE : rw_cells asegs m1 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (SB + 137438953472))]),
      forall (T4096 : 4096 <= al_t L),
      forall (ABF : SB + c * 4294967296 <= AB ∧ AB + size_of_class c <= SB + c * 4294967296 + 3758096384),
      forall (RZ : 16 <= rz_size n <= 2048),
      forall (SHB : SA + shlen (size_of_class c) <= 17594333495296),
      forall (SPOS : 0 < size_of_class c),
      forall (SHL : 0 <= shlen (size_of_class c)),
      forall (SA0 : 2147450880 <= SA),
      forall (ABE : AB = SB + c * 4294967296 + kk * size_of_class c),
      forall (KS : kk * size_of_class c + size_of_class c <= 3758096384),
      forall (FIT : shlen (rz_size n) + granules n <= shlen (size_of_class c)),
      forall (S8 : size_of_class c mod 16 = 0),
      forall (S32 : 32 <= size_of_class c),
      forall (RZ16 : rz_size n mod 16 = 0),
      forall (AB16 : AB mod 16 = 0),
      forall (GP : 1 <= granules n),
      forall (SHR0 : 0 <= shlen (rz_size n)),
      forall (SHG : shlen (8 * granules n) = granules n),
      forall (SHU : shad (AB + rz_size n) = SA + shlen (rz_size n)),
      forall (USZ : rz_size n + 8 * granules n <= size_of_class c),
      forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
      forall (MU2 : munch [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c); (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)] m m1),
      forall (MU3 : munch [(bv_unsigned sp - 1184, bv_unsigned sp)] m m1),
      forall (MU5 : munch [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c); (SA, SA + shlen (size_of_class c))] m m1),
      forall (WM : wmono asegs m m1),
      forall (ST : stk asegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR : rw_cells asegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (K0 : SB <= AB + rz_size n - 16),
      forall (K1 : AB + rz_size n - 16 < SB + 137438953472),
      forall (a6' a7' : word),
      forall (RZS : rz_size n - 16 < size_of_class c),
      forall (KB : 0 <= kk < 2 ^ 31),
      forall (KX : 0 <= kk * 4294967296 < 2 ^ 64),
      forall (KSP : 0 <= kk * size_of_class c),
      forall (DIVK : (AB + rz_size n - 16 - SB) mod 2 ^ 32 / size_of_class c = kk),
      forall (K5 : SB <= AB),
      forall (K6 : AB < SB + 137438953472),
      forall (K7 : AB = AB + rz_size n - 16),
      evtF asegs RNG (λ ms' : machine_state, implS asegs RNG (aembed ATOP (recycle_chunk st (CPrim c n) k)) (epostF Q) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 ((kk + 1) * size_of_class c))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrAU.d__ZN6__asanL8instanceE)) TEmpty) (Some (Z_to_bv 64 (SB + 137438953472))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some (Z_to_bv 64 (AB + rz_size n - 16))) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AB)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SB + 137438953472))) TEmpty) (Some (Z_to_bv 64 CBO)) (TNode TEmpty (Some s8) TEmpty)) (Some (Z_to_bv 64 ATP)) (TNode (TNode TEmpty (Some (Z_to_bv 64 137438953472)) TEmpty) (Some (Z_to_bv 64 (-1))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AB)) TEmpty) (Some (Z_to_bv 64 SB)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (kk * size_of_class c))) (TNode TEmpty (Some t5) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE + 0x110))) fc None m1 (seg_rom asegs)).
  Proof.
    intros RNG R k Q ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st X b rest CBO lo sj CBP RCB c kk SLB MUB n NB CEIL LO m1 MI CB QS PB KK AB EAB BM b1 BH BJ SA ESA SHS CI CR ACC LCC MC0 MCB STJ M3 REG FA LFR USJ LSJ AZ SB ESB SBE MFA1 NFM MFA2 MFA3 SP1 SP2 SP3 CX1 CX2 TT1 TT2 D1 D2 D3 RIMG RCTX RTT RRI RFA AIC TIC TAL RSTK RSL RSH KONT B1R PCc TIc TKc T88 TSD CTc ISB ISE T4096 ABF RZ SHB SPOS SHL SA0 ABE KS FIT S8 S32 RZ16 AB16 GP SHR0 SHG SHU USZ SPR MU2 MU3 MU5 WM ST junk FR K0 K1 a6' a7' RZS KB KX KSP DIVK K5 K6 K7.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    (*               (    (4), proof only): branch 1 of the beq s2,s1 split, rz = 16 *)
        (* goal 1, rz = 16: the header is at the slot's start *)
        assert (RZE : rz_size n = 16) by lia.
        clear BM.
        tr3_junk MU3 WM BJ.
        destruct BJ as [bsJ BJ].
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BP : junk_at mm AB (rz_size n - 16)) by (rewrite RZE, Z.sub_diag; apply junk_nil0; lia) end.
        (* goal 2, 16 < rz: the magic word at the slot's start is cleared *)
        clear MU3.
        (* both at [a1115]: the header's state CAS, 3 -> 0 *)
        destruct BP as [bsP BP].
        clear DIVK KX KSP KB K0 K1 K5 K6 K7.
        box MFA1; box MFA2; box MFA3; box LFR; box LCC; box MC0; box MCB.
        zstep.                                  (* and a2,s1,-4 *)
        zstep.                                  (* sll a0,s1,3 *)
        step.                                   (* li a1,255 *)
        step.                                   (* li a3,3 *)
        change 18446744073709551612 with (2^64 - 2^2).
        rewrite land_align_down by lia.
        replace (AB + rz_size n - 16 - (AB + rz_size n - 16) mod 2 ^ 2) with (AB + rz_size n - 16)
               by (clear - AB16 RZ16; Z.div_mod_to_equations; lia).
        zstep.                                  (* sllw a4,a1,a0 *)
        zstep.                                  (* sllw a3,a3,a0 *)
        replace ((Z.shiftl (AB + rz_size n - 16) 3 mod 18446744073709551616) mod 32) with 0
               by (rewrite Z.shiftl_mul_pow2 by lia; clear - AB16 RZ16 RZ ABF SP1 SP2 ATHI; Z.div_mod_to_equations; lia).
        change (bv_swrap 32 (Z.shiftl 255 0)) with 255.
        change (bv_swrap 32 (Z.shiftl 3 0)) with 3.
        apply (rw_hdr_to_C4 _ _ 3 b1 _ ltac:(lia) ltac:(lia)) in BH.
        assert (AMO4 : amo_aligned AW (Z_to_bv 64 (AB + rz_size n - 16)) = true)
               by (apply amo_alignedW_intro; [lia| clear - AB16 RZ16; Z.div_mod_to_equations; lia]).
        amo_stepA AMO4.                         (* lr.w a1,(a2) *)
        rewrite sx32_lit by lia.
        zstep.                                  (* and a5,a1,a4 *)
        rewrite (byte0_of_word 3 b1) by lia.
        (step; if_lit).                         (* bne a5,a3 *)
        zstep.                                  (* xor a5,a1,zero *)
        zstep.                                  (* and a5,a5,a4 *)
        zstep.                                  (* xor a5,a1,a5 *)
        rewrite (byte0_cas 3 0 b1) by lia.
        amo_stepA AMO4.                         (* sc.w a5,a5,(a2) *)
        (step; if_lit).                         (* bnez a5 *)
        apply (rw_C4_to_hdr _ _ 0 b1 _ ltac:(lia) ltac:(lia)) in BH.
        clear AMO4.
        (* PoisonShadow(the user beginning, RoundUpTo(n, 8), 0xfa) *)
        step.                                   (* lhu a1,2(s1) *)
        step.                                   (* lwu a2,4(s1) *)
        step.                                   (* add a0,s1,16 *)
        zstep.                                  (* sll a1,a1,32 *)
        zstep.                                  (* or a1,a1,a2 *)
        zstep.                                  (* add a1,a1,7 *)
        zstep.                                  (* and a1,a1,-8 *)
        step.                                   (* li a2,250 *)
        setreg 11 (Z_to_bv 64 (8 * granules n)) ltac:(clear - NB; rewrite zx16_lit, zx32_lit by lia;
               rewrite !unsigned_lit by lia; change (Z.shiftl 0 32) with 0; rewrite Z.mod_0_l by lia; rewrite Z.lor_0_l;
               rewrite (Z.mod_small (n + 7)) by lia; change 18446744073709551608 with (2^64 - 2^3);
               rewrite land_align_down by lia; f_equal; unfold granules, shlen; rewrite Z.shiftr_div_pow2 by lia;
               change (2^3) with 8; Z.div_mod_to_equations; lia).
        setreg 10 (Z_to_bv 64 (AB + rz_size n)) ltac:(f_equal; lia).
        (* the slot's shadow in three: the left redzone, the user granules (0xfd), the rest *)
        unfold slot_shadow_bytes in SHS.
        cbv beta iota zeta in SHS.
        rewrite QS in SHS.
        cbv iota in SHS.
        change (xb_n b) with n in SHS.
        replace (Z.to_nat (shlen (size_of_class c)))
               with (Z.to_nat (shlen (rz_size n)) + Z.to_nat (granules n)
                     + Z.to_nat (shlen (size_of_class c) - shlen (rz_size n) - granules n))%nat in SHS
               by (clear - FIT GP SHR0; lia).
        pose proof (cb_split3 _ _ _ _ _ _ _ _ (repeat_length _ _) (repeat_length _ _) (repeat_length _ _) SHS)
               as (SH1 & SH2 & SH3).
        clear SHS.
        rewrite (Z2Nat.id (shlen (rz_size n))) in SH2, SH3 by exact SHR0.
        rewrite (Z2Nat.id (granules n)) in SH3 by lia.
        rewrite <- Z.add_assoc in SH3.
        rewrite <- SHU in SH2.
        rewrite <- SHG in SH2.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (PC5 : poison_cells mm)
                 by (eapply poison_cells_frame; [exact PCc| exact MU5| exact WM| repeat constructor; cbn [fst]; unfold AIMG_HI; lia]) end.
        clear PCc.
        (* the call composes only MU8 (frame + shadow); MU2 / MU5 take it after by sub_fp, without lia *)
        box MU2; box MU5.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp); (SA, SA + shlen (size_of_class c))] mm)
                 as MU8 end.
        box ST.
        (*               (   ,            ENGINE `call` recipe): the callee's own premise SH2 and the mod / div facts out of
           the transport's lia; the call one sentence per goal (ENGINE rows in                       ) *)
        box SH2; box AB16; box RZ16; box S8; box TAL; box SP3; box ESA.
        step.                                   (* jal PoisonShadow *)
        call_sp (poison_shadow_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _
                        (AB + rz_size n) (8 * granules n) 250 lo _);
               [unboxed ST| exact CEIL| lia| exact MI| exact PC5| reflexivity| reflexivity| reflexivity
               | clear - AB16 RZ16; unbox AB16; unbox RZ16; Z.div_mod_to_equations; lia| lia| lia| unfold ablk; right; lia| lia| lia| lia| unboxed SH2|].
        clear SH2; unbox AB16; unbox RZ16; unbox S8; unbox TAL; unbox SP3; unbox ESA.
        unbox MU2; unbox MU5.
        assert (SUB2 : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp); (SA, SA + shlen (size_of_class c))]
                                [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                 (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)])
               by (intros xq (O1 & O2 & O3 & O4 & _); exact (conj O1 (conj O3 I))).
        assert (SUB5 : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp); (SA, SA + shlen (size_of_class c))]
                                [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                 (SA, SA + shlen (size_of_class c))])
               by (intros xq (O1 & O2 & O3 & _); exact (conj O1 (conj O3 I))).
        pose proof (munch_trans _ _ _ _ MU2 (munch_weaken _ _ _ _ SUB2 MU8)) as MU2'.
        pose proof (munch_trans _ _ _ _ MU5 (munch_weaken _ _ _ _ SUB5 MU8)) as MU5'.
        clear MU2 MU5 MU8 SUB2 SUB5.
        rename MU2' into MU2; rename MU5' into MU5.
        try clear ST.
        match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
        try rename MI0 into MI.
        (* the slot's shadow is all 0xfa *)
        match goal with H : rw_cells asegs _ (shad _) _ |- _ => rename H into SH2 end.
        rewrite SHU, SHG in SH2.
        pose proof (fill_merge _ _ _ _ _ SH1 SH2 SHR0 ltac:(lia)) as SHF.
        pose proof (fill_merge _ _ _ _ _ SHF SH3 ltac:(lia) ltac:(clear - FIT; lia)) as SHF'.
        clear SH1 SH2 SH3 SHF.
        replace (shlen (rz_size n) + granules n + (shlen (size_of_class c) - shlen (rz_size n) - granules n))
               with (shlen (size_of_class c)) in SHF' by lia.
        unfold fill_at in SHF'.
        rename SHF' into SHF.
        (* the thread's cells cross the slot's stores and PoisonShadow (MU5) *)
        unbox CTc; unbox USJ.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (CTc' : rw_cells asegs mm (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])
                 by (eapply cells_frame; [exact CTc| exact MU5| exact WM|];
                     change (Z.of_nat (cells_size _)) with 8; cbn [disjoint_from]; unbox D2; unfold sclr, KLS in CX1;
                     clear - D2 CX1 CX2 CEIL LO ABF CR SP2 SHB SA0 SPR; lia);
               assert (USJ' : u64arr asegs mm (al_t L + 2800) sj)
                 by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJ| exact MU5| exact WM|]; rewrite LSJ;
                     change (Z.of_nat 46) with 46; cbn [disjoint_from]; unbox D3; unfold sclr, KLS in TT1;
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP2 SHB SA0 SPR; lia) end.
        clear CTc USJ MU5.
        rename CTc' into CTc; rename USJ' into USJ.
        (* GetCurrentThreadStats; MU8 again for the call *)
        box MU2.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp)] mm) as MU8 end.
        box ST.
        box AB16; box RZ16; box S8; box TAL; box SP3; box ESA.   (*               (   ): as at the PoisonShadow call *)
        step.                                   (* jal GetCurrentThreadStats *)
        call_sp (F_aalloc3.thread_stats_spec RNG (al_ctx L) (al_t L) lo);
               [unboxed ST| exact CEIL| lia| exact MI| reflexivity| exact TIc| exact TKc| exact T88| exact TSD| exact CTc
               | lia| lia| exact TIC| lia|].
        unbox AB16; unbox RZ16; unbox S8; unbox TAL; unbox SP3; unbox ESA.
        unbox MU2.
        assert (SUB2 : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp)]
                                [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                 (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)])
               by (intros xq (O1 & _); exact (conj O1 I)).
        pose proof (munch_trans _ _ _ _ MU2 (munch_weaken _ _ _ _ SUB2 MU8)) as MU2'.
        clear MU2 MU8 SUB2.
        rename MU2' into MU2.
        try clear ST.
        match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
        try rename MI0 into MI.
        (* thread_stats.real_frees++, really_freed += n *)
        lstep.                                  (* lhu a1,2(s1) *)
        lstep.                                  (* lwu a2,4(s1) *)
        aload USJ 6 (al_t L + 2800 + 48).       (* ld a3,48(a0) *)
        aload USJ 5 (al_t L + 2800 + 40).       (* ld a4,40(a0) *)
        zstep.                                  (* sll a1,a1,32 *)
        zstep.                                  (* or a1,a1,a2 *)
        rewrite ?Z.lor_0_l.
        zstep.                                  (* add a1,a1,a3 *)
        zstep.                                  (* add a4,a4,1 *)
        (* the slot's cells and ISB cross the two stores boxed (their separations from the thread are disjunctions) *)
        box BH; box BJ; box BP; box SHF; box ISB; box CB.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               pose proof (munch_refl [(al_t L + 2800, al_t L + 3168)] mm) as MU6;
               pose proof (wmono_refl asegs mm) as WM6 end.
        astore USJ 5.                           (* sd a4,40(a0) *)
        astore USJ 6.                           (* sd a1,48(a0) *)
        unbox BH; unbox BJ; unbox BP; unbox SHF; unbox ISB; unbox CB.
        trc MU6 WM6 BH ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox D3;
               clear - D3 ABF CR SP2 RZ USZ GP; lia).
        trc MU6 WM6 BJ ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox D3;
               clear - D3 ABF CR SP2 RZ USZ GP; lia).
        trc MU6 WM6 BP ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox D3;
               clear - D3 ABF CR SP2 RZ USZ GP; lia).
        trc MU6 WM6 SHF ltac:(cbn [disjoint_from cells_size csize Nat.add]; unfold sclr, KLS in TT1;
               clear - TT1 SHB SA0 SHL; lia).
        trc MU6 WM6 ISB ltac:(cbn [disjoint_from cells_size csize Nat.add]; unfold iclr, AIMG_LO, AIMG_HI in TIC;
               clear - TIC; lia).
        trc MU6 WM6 CB ltac:(cbn [disjoint_from cells_size csize Nat.add]; clear - CBP CEIL LO TT2; lia).
        clear MU6 WM6.
        (* the tail: the slot is the primary's, so Deallocate on the thread's cache *)
        step; if_cases K8; zify_cond K8; [exfalso; lia|].     (* beqz s2 *)
        step.                                   (* ld a1,32(s3) *)
        step; if_cases K9; zify_cond K9; [exfalso; lia|].     (* bltu s2,a1 *)
        step.                                   (* add s4,a1,s4 *)
        step; if_cases K10; zify_cond K10; [exfalso; lia|].   (* bgeu s2,s4 *)
        step.                                   (* ld a0,0(s0) *)
        step.                                   (* sub a1,s2,a1 *)
        step.                                   (* sll a1,a1,27 *)
        step.                                   (* srl a2,a1,59 *)
        setreg 12 (Z_to_bv 64 c) ltac:(
               rewrite (unsigned_lit AB) by lia; rewrite (unsigned_lit SB) by lia; rewrite (unsigned_lit (AB - SB)) by lia;
               rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 27) with 134217728;
               rewrite unsigned_lit by lia; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 59) with 576460752303423488;
               f_equal; rewrite ABE; clear - KS KK SPOS CR;
               replace ((SB + c * 4294967296 + kk * size_of_class c - SB) * 134217728)
                 with (kk * size_of_class c * 134217728 + c * 576460752303423488) by ring;
               rewrite Z.div_add by lia; rewrite Z.div_small by nia; lia).
        step.                                   (* auipc a1 *)
        step.                                   (* add a1,a1,1704: the allocator *)
        step.                                   (* mv a3,s2 *)
        do 6 step.                              (* the callee-saved reloads *)
        step.                                   (* add sp,sp,48 *)
        step.                                   (* j Deallocate *)
        release_frame FR ST (bv_unsigned sp).
        ihere.
        cbn [recycle_chunk].
        (* ---- the layout facts the end needs: the class's free array above the slot, its shadow above the slot's ---- *)
        unbox LCC; unbox LFR; unbox MC0; unbox MCB; unbox MFA1; unbox MFA2; unbox MFA3; unbox D1; unbox D2; unbox D3.
        assert (FA0 : SB + c * 4294967296 + 3758096384 = afreearr L c)
               by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; rewrite <- ESB; reflexivity).
        assert (FA1 : AB + size_of_class c <= afreearr L c) by (rewrite <- FA0; clear - ABE SLB MUB; lia).
        assert (FA2 : afreearr L c + K_FREEARR_MAX <= SB + 137438953472)
               by (rewrite <- FA0; unfold K_FREEARR_MAX; clear - CR; lia).
        assert (AFM8 : afreearr L c mod 8 = 0) by (rewrite <- FA0; clear - SP3; lia).
        assert (FS1 : SA + shlen (size_of_class c) <= shad (afreearr L c))
               by (rewrite ESA, <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; apply shad_sep; [exact FA1| clear - AB16; lia]).
        assert (FS2 : shad (afreearr L c) + shlen K_FREEARR_MAX <= 17594333495296)
               by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; clear - FA2 SP2 ATHI AFM8; unfold K_FREEARR_MAX, ASHOFF in *;
                   Z.div_mod_to_equations; lia).
        assert (MF8 : c_mapped_free_array (get_cls st c) mod 8 = 0) by (unfold K_FREEARR_MAP in MFA2; clear - MFA2; lia).
        assert (AZE1 : shad (afreearr L c + c_mapped_free_array (get_cls st c))
                            = shad (afreearr L c) + shlen (c_mapped_free_array (get_cls st c)))
               by (apply shad_add_shlen; exact AFM8).
        assert (AZE2 : shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))
                            = shlen K_FREEARR_MAX - shlen (c_mapped_free_array (get_cls st c)))
               by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - MF8; Z.div_mod_to_equations; lia).
        assert (SMX : 0 <= shlen (c_mapped_free_array (get_cls st c)) <= shlen K_FREEARR_MAX)
               by (rewrite !shlen_div; unfold K_FREEARR_MAX in *; clear - MFA1; Z.div_mod_to_equations; lia).
        assert (NF4 : 0 <= 4 * c_num_freed (get_cls st c) <= K_FREEARR_MAX)
               by (clear - LFR MFA3 MC0; lia).
        unfold sclr, KLS in CX1, TT1.
        (* ---- the representation at the end memory: MU2 (frame, slot, slot shadow, stats words) ---- *)
        lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (ACC' : acache_cells L st (ARecycleS.x_busy_set X rest) mm c)
                 by (eapply (acache_cells_frame L _ m mm MU2 WM st st X (ARecycleS.x_busy_set X rest) c ACC);
                     [reflexivity| reflexivity| reflexivity|];
                     unfold acache_addr; cbn [disjoint_from];
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP2 SHB SA0 SHL; lia);
               assert (STJ' : exists stj, rw_cells asegs mm (acache_addr L 0 + 2576) [C8 stj])
                 by (unbox STJ; destruct STJ as [stj STJ]; exists stj;
                     eapply cells_frame; [exact STJ| exact MU2| exact WM|];
                     change (Z.of_nat (cells_size _)) with 8; unfold acache_addr; cbn [disjoint_from];
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP2 SHB SA0 SHL; lia);
               assert (M3' : F_aensure.m3_cells L mm)
                 by (eapply (F_aensure.m3_cells_frame L m mm _ M3 MU2 WM);
                     unfold iclr, AIMG_HI, AIMG_LO in *;
                     repeat (apply Forall_cons; [cbn [fst snd]; split;
                       clear - D1 D2 CX1 CX2 TT2 TIC AIC CEIL LO ABF CR SP1 SP2 SHB SA0 SHL; lia|]);
                     apply Forall_nil);
               assert (REG' : aregion_cells L st mm c)
                 by (eapply (aregion_cells_frame L _ m mm MU2 WM st st c REG); [reflexivity| reflexivity| reflexivity
                     | reflexivity|]; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; rewrite <- ESB;
                     change (2^37) with 137438953472; cbn [disjoint_from];
                     clear - D3 TT2 CEIL LO ABF CR SP1 SP2 SHB SA0 SHL; lia);
               assert (FA' : afreearray L st (ARecycleS.x_busy_set X rest) mm c)
                 by (unfold afreearray in FA |- *; cbv zeta in FA |- *; unfold ARecycleS.x_busy_set; cbn [x_cls]; destruct FA as (FAa & FAb & FAc);
                     split; [| split];
                     [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact FAa| exact MU2| exact WM|]; rewrite length_map, LFR
                     | eapply junk_frame; [exact FAb| exact MU2| exact WM|]; intros _
                     | eapply junk_frame; [exact FAc| exact MU2| exact WM|]; intros _ ];
                     cbn [disjoint_from];
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP1 SP2 SHB SA0 SHL FA1 FA2 FA0 FS1 FS2 NF4 MFA1 SMX;
                     unfold K_FREEARR_MAX in *; lia);
               assert (AZ' : azero mm (shad (afreearr L c + c_mapped_free_array (get_cls st c)))
                                     (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))))
                 by (eapply azero_frame; [exact AZ| exact MU2| exact WM|]; intros _; rewrite AZE1, AZE2;
                     cbn [disjoint_from];
                     clear - TT1 TT2 CEIL LO ABF CR SP1 SP2 SHB SA0 SHL FA1 FA2 FS1 FS2 SMX; lia) end.
        (* ---- the slot (junk) and its shadow (all 0xfa) at the end memory, and their separation from W6's writes ---- *)
        lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (JK : junk_at mm AB (size_of_class c))
                 by (pose proof (junk_of_cells _ _ _ BH) as BH0; change (Z.of_nat (cells_size _)) with 16 in BH0;
                     replace (AB + rz_size n - 16) with (AB + (rz_size n - 16)) in BH0 by lia;
                     assert (BP0 : junk_at mm AB (rz_size n - 16)) by (exists bsP; exact BP);
                     pose proof (junk_merge _ _ _ _ BP0 BH0 ltac:(lia) ltac:(lia)) as J1;
                     replace (rz_size n - 16 + 16) with (rz_size n) in J1 by lia;
                     assert (BJ0 : junk_at mm (AB + rz_size n) (size_of_class c - rz_size n)) by (exists bsJ; exact BJ);
                     pose proof (junk_merge _ _ _ _ J1 BJ0 ltac:(lia) ltac:(lia)) as J2;
                     replace (rz_size n + (size_of_class c - rz_size n)) with (size_of_class c) in J2 by lia;
                     exact J2) end.
        assert (DIS : disjoint_from (ARecycleS.lcd_W L c sp ARecycleS.LCD_STK) AB (size_of_class c))
               by (unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr, aregion_info, ARI_STRIDE,
                     K_SPACE_SIZE; rewrite <- ESB; change (2^37) with 137438953472; cbn [disjoint_from];
                   clear - D3 TT2 CEIL LO ABF CR SP1 SP2 FA1 FA2 FS2 SHB SA0 SHL; lia).
        assert (DSH : disjoint_from (ARecycleS.lcd_W L c sp ARecycleS.LCD_STK) SA (shlen (size_of_class c)))
               by (unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr, aregion_info, ARI_STRIDE,
                     K_SPACE_SIZE; rewrite <- ESB; change (2^37) with 137438953472; cbn [disjoint_from];
                   clear - TT1 TT2 CEIL LO ABF CR SP1 SP2 FA0 FA1 FA2 FS1 FS2 SHB SA0 SHL; lia).
        assert (SUBA : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                    (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)]
                            ((AB, AB + size_of_class c) :: (SA, SA + shlen (size_of_class c))
                             :: ARecycleS.lcd_W L c sp ARecycleS.QCR_STK))
               by (intros xq OK; unfold ARecycleS.lcd_W in OK;
                   destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & _);
                   exact (conj O3 (conj O1 (conj O2 (conj O9 I))))).
        assert (SUBB : sub_fp (ARecycleS.lcd_W L c sp ARecycleS.LCD_STK)
                            ((AB, AB + size_of_class c) :: (SA, SA + shlen (size_of_class c))
                             :: ARecycleS.lcd_W L c sp ARecycleS.QCR_STK))
               by (intros xq OK; unfold ARecycleS.lcd_W in OK |- *;
                   destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & _);
                   refine (conj _ (conj O4 (conj O5 (conj O6 (conj O7 (conj O8 (conj O9 I)))))));
                   unfold ARecycleS.QCR_STK, ARecycleS.LCD_STK, ARecycleS.RTA_STK in *; clear - O3; lia).
        (* W6 on the thread's cache, the chunk's slot and the busy list without it *)
        eapply (LCD RNG R k Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ L st
                       (ARecycleS.x_busy_set X rest) c kk lo _);
               [unfold K_FREEARR_OFF; clear - SLB MUB; lia
               | exact ST| exact CEIL| unfold ARecycleS.LCD_STK, ARecycleS.RTA_STK; lia| exact MI| reflexivity
               | reflexivity| reflexivity| reflexivity| rewrite EAB; reflexivity| exact KK| idtac| exact RSTK| idtac].
        (* lcd_pre at the end memory *)
        try (lazymatch goal with |- ARecycleS.lcd_pre _ _ _ _ _ _ _ => idtac end;
               unfold ARecycleS.lcd_pre; cbv zeta; unfold aregion_info, ARI_STRIDE;
               unfold K_NUM_CLASSES, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, AIMG_HI, sclr, KLS; rewrite <- ESB;
               change (2^37) with 137438953472;
               repeat (lazymatch goal with |- _ /\ _ => split end);
               first [assumption | exact USJ | (rewrite ?upd_length; exact LSJ) | (clear - CR MFA1; lia)]).
        (* the continuation: KONT, the slot and its shadow carried across W6's writes *)
        intros st' X' RNG' m' y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 FP EST LR LRB MUL WML MIL STL M3L.
        eapply KONT; [exact FP| exact EST| exact LR| exact LRB
               | eapply junk_frame; [exact JK| exact MUL| exact WML| intros _; exact DIS]
               | unfold slot_shadow_bytes; eapply fill_frame; [exact SHF| exact MUL| exact WML| intros _; exact DSH]
               | eapply munch_trans; [eapply munch_weaken; [exact SUBA| exact MU2]| eapply munch_weaken; [exact SUBB| exact MUL]]
               | eapply wmono_trans; [exact WM| exact WML]
               | exact MIL| exact STL| exact M3L].
  Qed.

  (**               (    (4), proof only): branch 2 of qcrp_spec, cut out of the theorem at the branch start; the
      statement is the proof state there (Show), the proof the original tactics *)
  Lemma qcrp_branch2 :
      forall (RNG : footprint),
      forall (R : Type),
      forall (k : astate → AM R),
      forall (Q : R → footprint → machine_state → Prop),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (F : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : amem),
      forall (L : alayout),
      forall (st : astate),
      forall (X : aconc),
      forall (b : xbusy),
      forall (rest : list xbusy),
      forall (CBO lo : Z),
      forall (sj : list word),
      forall (CBP : bv_unsigned sp <= CBO),
      forall (RCB : rng RNG CBO 8),
      let c : Z := xb_class b in
      let kk : Z := xb_slot b in
      forall (SLB : (kk + 1) * size_of_class c <= c_mapped_user (get_cls st c)),
      forall (MUB : c_mapped_user (get_cls st c) <= 3758096384),
      let n : Z := xb_n b in
      forall (NB : 0 < n < 2 ^ 32),
      forall (CEIL : ATOP <= lo),
      forall (LO : lo <= bv_unsigned sp - 1184),
      forall (m1 : amem),
      forall (MI : mem_inv asegs m1),
      forall (CB : rw_cells asegs m1 CBO [C8 (Z_to_bv 64 (acache_addr L 0))]),
      forall (QS : xb_st b = BQuar),
      forall (PB : x_busy X ≡ₚ b :: rest),
      forall (KK : 0 <= kk < ndist st c),
      forall (AB : Z),
      forall (EAB : AB = aslot_addr L c kk),
      forall (BM : 16 < rz_size n → rw_cells asegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 (AB + rz_size n - 16))] ∧ junk_at m (AB + 16) (rz_size n - 32)),
      forall (b1 : Z),
      forall (BH : rw_cells asegs m1 (AB + rz_size n - 16) [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 (xb_ctx b))]),
      forall (BJ : junk_at m (AB + rz_size n) (size_of_class c - rz_size n)),
      forall (SA : Z),
      forall (ESA : SA = AB / 8 + ASHOFF),
      forall (SHS : rw_cells asegs m1 SA [Cells.CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) (Some b))]),
      forall (CI : a_cinit st = true),
      forall (CR : 1 <= c < 32),
      forall (ACC : acache_cells L st X m c),
      forall (LCC : Z.of_nat (length (xc_cache (x_cls X c))) = c_count (get_cls st c)),
      forall (MC0 : 0 < max_count st c),
      forall (MCB : c_count (get_cls st c) <= max_count st c),
      forall (STJ : boxed (∃ stj : word, rw_cells asegs m (acache_addr L 0 + 2576) [C8 stj])),
      forall (M3 : F_aensure.m3_cells L m),
      forall (REG : aregion_cells L st m c),
      forall (FA : afreearray L st X m c),
      forall (LFR : Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c)),
      forall (USJ : boxed (u64arr asegs m (al_t L + 2800) sj)),
      forall (LSJ : length sj = 46%nat),
      forall (AZ : azero m (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))),
      forall (SB : Z),
      forall (ESB : SB = al_space_beg L),
      forall (SBE : a_space_beg st = SB),
      forall (MFA1 : 0 <= c_mapped_free_array (get_cls st c) <= K_FREEARR_MAX),
      forall (NFM : 4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c)),
      forall (MFA2 : c_mapped_free_array (get_cls st c) mod K_FREEARR_MAP = 0),
      forall (MFA3 : 4 * (c_num_freed (get_cls st c) + max_count st c / 2) <= K_FREEARR_MAX),
      forall (SP1 : 17594333495296 <= SB),
      forall (SP2 : SB + 137438953472 + 4096 <= ATOP),
      forall (SP3 : SB mod 65536 = 0),
      forall (CX1 : sclr (al_ctx L) 65536),
      forall (CX2 : al_ctx L + 4096 <= ATOP),
      forall (TT1 : sclr (al_t L) 4096),
      forall (TT2 : al_t L + 4096 <= ATOP),
      forall (D1 : boxed (al_ctx L + 4096 <= al_t L ∨ al_t L + 4096 <= al_ctx L)),
      forall (D2 : boxed (al_ctx L + 4096 <= SB ∨ SB + 137438953472 + 4096 <= al_ctx L)),
      forall (D3 : boxed (al_t L + 4096 <= SB ∨ SB + 137438953472 + 4096 <= al_t L)),
      forall (RIMG : rng_aimg RNG),
      forall (RCTX : rng RNG (al_ctx L) 4096),
      forall (RTT : rng RNG (al_t L) 4096),
      forall (RRI : rng RNG (SB + 137438953472 + c * 128) 128),
      forall (RFA : rng RNG (afreearr L c) (c_mapped_free_array (get_cls st c))),
      forall (AIC : AddrAU.img_hi <= al_ctx L),
      forall (TIC : iclr (al_t L) 4096),
      forall (TAL : al_t L mod 4096 = 0),
      forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
      forall (RSL : rng RNG AB (size_of_class c)),
      forall (RSH : rng RNG SA (shlen (size_of_class c))),
      forall (KONT : ∀ (st' : astate) (X' : aconc) (RNG' : footprint) (m' : amem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), fp_le RNG RNG' → st' = AsanCtrlSt.cache_dealloc_st st c → ARecycleS.lcd_ret L st (ARecycleS.x_busy_set X rest) c kk m st' X' m' → ARecycleS.lcd_retB L RNG' st st' c m' → junk_at m' AB (size_of_class c) → rw_cells asegs m' SA [Cells.CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) None)] → munch ((AB, AB + size_of_class c) :: (SA, SA + shlen (size_of_class c)) :: ARecycleS.lcd_W L c sp ARecycleS.QCR_STK) m m' → wmono asegs m m' → mem_inv asegs m' → stk asegs m' lo (bv_unsigned sp) → F_aensure.m3_cells L m' → implS asegs RNG' (aembed ATOP (k st')) (epostF Q) (MS (mkR ra sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))),
      forall (B1R : 0 <= b1 < 256),
      forall (PCc : poison_cells m),
      forall (TIc : rw_cells asegs m1 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
      forall (TKc : rw_cells asegs m1 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
      forall (T88 : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
      forall (TSD : rw_cells asegs m1 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 (al_ctx L))]),
      forall (CTc : boxed (rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])),
      forall (ISB : rw_cells asegs m1 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x20)) [C8 (Z_to_bv 64 SB)]),
      forall (ISE : rw_cells asegs m1 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x30)) [C8 (Z_to_bv 64 (SB + 137438953472))]),
      forall (T4096 : 4096 <= al_t L),
      forall (ABF : SB + c * 4294967296 <= AB ∧ AB + size_of_class c <= SB + c * 4294967296 + 3758096384),
      forall (RZ : 16 <= rz_size n <= 2048),
      forall (SHB : SA + shlen (size_of_class c) <= 17594333495296),
      forall (SPOS : 0 < size_of_class c),
      forall (SHL : 0 <= shlen (size_of_class c)),
      forall (SA0 : 2147450880 <= SA),
      forall (ABE : AB = SB + c * 4294967296 + kk * size_of_class c),
      forall (KS : kk * size_of_class c + size_of_class c <= 3758096384),
      forall (FIT : shlen (rz_size n) + granules n <= shlen (size_of_class c)),
      forall (S8 : size_of_class c mod 16 = 0),
      forall (S32 : 32 <= size_of_class c),
      forall (RZ16 : rz_size n mod 16 = 0),
      forall (AB16 : AB mod 16 = 0),
      forall (GP : 1 <= granules n),
      forall (SHR0 : 0 <= shlen (rz_size n)),
      forall (SHG : shlen (8 * granules n) = granules n),
      forall (SHU : shad (AB + rz_size n) = SA + shlen (rz_size n)),
      forall (USZ : rz_size n + 8 * granules n <= size_of_class c),
      forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
      forall (MU2 : munch [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c); (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)] m m1),
      forall (MU3 : munch [(bv_unsigned sp - 1184, bv_unsigned sp)] m m1),
      forall (MU5 : munch [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c); (SA, SA + shlen (size_of_class c))] m m1),
      forall (WM : wmono asegs m m1),
      forall (ST : stk asegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR : rw_cells asegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (K0 : SB <= AB + rz_size n - 16),
      forall (K1 : AB + rz_size n - 16 < SB + 137438953472),
      forall (a6' a7' : word),
      forall (RZS : rz_size n - 16 < size_of_class c),
      forall (KB : 0 <= kk < 2 ^ 31),
      forall (KX : 0 <= kk * 4294967296 < 2 ^ 64),
      forall (KSP : 0 <= kk * size_of_class c),
      forall (DIVK : (AB + rz_size n - 16 - SB) mod 2 ^ 32 / size_of_class c = kk),
      forall (K5 : SB <= AB),
      forall (K6 : AB < SB + 137438953472),
      forall (K7 : AB ≠ AB + rz_size n - 16),
      evtF asegs RNG (λ ms' : machine_state, implS asegs RNG (aembed ATOP (recycle_chunk st (CPrim c n) k)) (epostF Q) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 ((kk + 1) * size_of_class c))) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrAU.d__ZN6__asanL8instanceE)) TEmpty) (Some (Z_to_bv 64 (SB + 137438953472))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some (Z_to_bv 64 (AB + rz_size n - 16))) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AB)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SB + 137438953472))) TEmpty) (Some (Z_to_bv 64 CBO)) (TNode TEmpty (Some s8) TEmpty)) (Some (Z_to_bv 64 ATP)) (TNode (TNode TEmpty (Some (Z_to_bv 64 137438953472)) TEmpty) (Some (Z_to_bv 64 (-1))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AB)) TEmpty) (Some (Z_to_bv 64 SB)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (kk * size_of_class c))) (TNode TEmpty (Some t5) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE + 0xf8))) fc None m1 (seg_rom asegs)).
  Proof.
    intros RNG R k Q ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st X b rest CBO lo sj CBP RCB c kk SLB MUB n NB CEIL LO m1 MI CB QS PB KK AB EAB BM b1 BH BJ SA ESA SHS CI CR ACC LCC MC0 MCB STJ M3 REG FA LFR USJ LSJ AZ SB ESB SBE MFA1 NFM MFA2 MFA3 SP1 SP2 SP3 CX1 CX2 TT1 TT2 D1 D2 D3 RIMG RCTX RTT RRI RFA AIC TIC TAL RSTK RSL RSH KONT B1R PCc TIc TKc T88 TSD CTc ISB ISE T4096 ABF RZ SHB SPOS SHL SA0 ABE KS FIT S8 S32 RZ16 AB16 GP SHR0 SHG SHU USZ SPR MU2 MU3 MU5 WM ST junk FR K0 K1 a6' a7' RZS KB KX KSP DIVK K5 K6 K7.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    (*               (    (4), proof only): branch 2 of the beq s2,s1 split, rz > 16 *)
        (* goal 1, rz = 16: the header is at the slot's start *)
        (* goal 2, 16 < rz: the magic word at the slot's start is cleared *)
        assert (RZG : 16 < rz_size n) by lia.
        destruct (BM RZG) as [BMc BMj].
        clear BM.
        tr3_c16 MU3 WM BMc.
        tr3_junk MU3 WM BMj.
        tr3_junk MU3 WM BJ.
        destruct BJ as [bsJ BJ].
        destruct BMj as [bsM BMj].
        assert (AMO8 : amo_aligned AD (Z_to_bv 64 AB) = true)
             by (apply amo_alignedD_intro; [lia| clear - AB16; Z.div_mod_to_equations; lia]).
        clear MU3.
        (step; step).                             (* auipc; ld a4: the magic *)
        amo_stepA_open AMO8. 1: solve_accs.       (* lr.d a3,(s2) *)
        (step; if_lit).                           (* bne a3,a4 *)
        amo_stepA_open AMO8. 1: solve_accs.       (* sc.d a0,zero,(s2) *)
        (step; if_lit).                           (* bnez a0 *)
        pose proof (junk_of_cells _ _ _ BMc) as BJ0.
        change (Z.of_nat (cells_size _)) with 16 in BJ0.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BP : junk_at mm AB (rz_size n - 16))
               by (replace (rz_size n - 16) with (16 + (rz_size n - 32)) by ring;                                
                   apply junk_merge; [exact BJ0| exists bsM; exact BMj| first [clear - RZG RZ16; lia | lia]| first [clear - RZG RZ16; lia | lia]]) end.
        clear BJ0 BMj BMc AMO8.
        (* both at [a1115]: the header's state CAS, 3 -> 0 *)
        destruct BP as [bsP BP].
        clear DIVK KX KSP KB K0 K1 K5 K6 K7.
        box MFA1; box MFA2; box MFA3; box LFR; box LCC; box MC0; box MCB.
        zstep.                                  (* and a2,s1,-4 *)
        zstep.                                  (* sll a0,s1,3 *)
        step.                                   (* li a1,255 *)
        step.                                   (* li a3,3 *)
        change 18446744073709551612 with (2^64 - 2^2).
        rewrite land_align_down by lia.
        replace (AB + rz_size n - 16 - (AB + rz_size n - 16) mod 2 ^ 2) with (AB + rz_size n - 16)
               by (clear - AB16 RZ16; Z.div_mod_to_equations; lia).
        zstep.                                  (* sllw a4,a1,a0 *)
        zstep.                                  (* sllw a3,a3,a0 *)
        replace ((Z.shiftl (AB + rz_size n - 16) 3 mod 18446744073709551616) mod 32) with 0
               by (rewrite Z.shiftl_mul_pow2 by lia; clear - AB16 RZ16 RZ ABF SP1 SP2 ATHI; Z.div_mod_to_equations; lia).
        change (bv_swrap 32 (Z.shiftl 255 0)) with 255.
        change (bv_swrap 32 (Z.shiftl 3 0)) with 3.
        apply (rw_hdr_to_C4 _ _ 3 b1 _ ltac:(lia) ltac:(lia)) in BH.
        assert (AMO4 : amo_aligned AW (Z_to_bv 64 (AB + rz_size n - 16)) = true)
               by (apply amo_alignedW_intro; [lia| clear - AB16 RZ16; Z.div_mod_to_equations; lia]).
        amo_stepA AMO4.                         (* lr.w a1,(a2) *)
        rewrite sx32_lit by lia.
        zstep.                                  (* and a5,a1,a4 *)
        rewrite (byte0_of_word 3 b1) by lia.
        (step; if_lit).                         (* bne a5,a3 *)
        zstep.                                  (* xor a5,a1,zero *)
        zstep.                                  (* and a5,a5,a4 *)
        zstep.                                  (* xor a5,a1,a5 *)
        rewrite (byte0_cas 3 0 b1) by lia.
        amo_stepA AMO4.                         (* sc.w a5,a5,(a2) *)
        (step; if_lit).                         (* bnez a5 *)
        apply (rw_C4_to_hdr _ _ 0 b1 _ ltac:(lia) ltac:(lia)) in BH.
        clear AMO4.
        (* PoisonShadow(the user beginning, RoundUpTo(n, 8), 0xfa) *)
        step.                                   (* lhu a1,2(s1) *)
        step.                                   (* lwu a2,4(s1) *)
        step.                                   (* add a0,s1,16 *)
        zstep.                                  (* sll a1,a1,32 *)
        zstep.                                  (* or a1,a1,a2 *)
        zstep.                                  (* add a1,a1,7 *)
        zstep.                                  (* and a1,a1,-8 *)
        step.                                   (* li a2,250 *)
        setreg 11 (Z_to_bv 64 (8 * granules n)) ltac:(clear - NB; rewrite zx16_lit, zx32_lit by lia;
               rewrite !unsigned_lit by lia; change (Z.shiftl 0 32) with 0; rewrite Z.mod_0_l by lia; rewrite Z.lor_0_l;
               rewrite (Z.mod_small (n + 7)) by lia; change 18446744073709551608 with (2^64 - 2^3);
               rewrite land_align_down by lia; f_equal; unfold granules, shlen; rewrite Z.shiftr_div_pow2 by lia;
               change (2^3) with 8; Z.div_mod_to_equations; lia).
        setreg 10 (Z_to_bv 64 (AB + rz_size n)) ltac:(f_equal; lia).
        (* the slot's shadow in three: the left redzone, the user granules (0xfd), the rest *)
        unfold slot_shadow_bytes in SHS.
        cbv beta iota zeta in SHS.
        rewrite QS in SHS.
        cbv iota in SHS.
        change (xb_n b) with n in SHS.
        replace (Z.to_nat (shlen (size_of_class c)))
               with (Z.to_nat (shlen (rz_size n)) + Z.to_nat (granules n)
                     + Z.to_nat (shlen (size_of_class c) - shlen (rz_size n) - granules n))%nat in SHS
               by (clear - FIT GP SHR0; lia).
        pose proof (cb_split3 _ _ _ _ _ _ _ _ (repeat_length _ _) (repeat_length _ _) (repeat_length _ _) SHS)
               as (SH1 & SH2 & SH3).
        clear SHS.
        rewrite (Z2Nat.id (shlen (rz_size n))) in SH2, SH3 by exact SHR0.
        rewrite (Z2Nat.id (granules n)) in SH3 by lia.
        rewrite <- Z.add_assoc in SH3.
        rewrite <- SHU in SH2.
        rewrite <- SHG in SH2.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (PC5 : poison_cells mm)
                 by (eapply poison_cells_frame; [exact PCc| exact MU5| exact WM| repeat constructor; cbn [fst]; unfold AIMG_HI; lia]) end.
        clear PCc.
        (* the call composes only MU8 (frame + shadow); MU2 / MU5 take it after by sub_fp, without lia *)
        box MU2; box MU5.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp); (SA, SA + shlen (size_of_class c))] mm)
                 as MU8 end.
        box ST.
        (*               (   ,            ENGINE `call` recipe): the callee's own premise SH2 and the mod / div facts out of
           the transport's lia; the call one sentence per goal (ENGINE rows in                       ) *)
        box SH2; box AB16; box RZ16; box S8; box TAL; box SP3; box ESA.
        step.                                   (* jal PoisonShadow *)
        call_sp (poison_shadow_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _
                        (AB + rz_size n) (8 * granules n) 250 lo _);
               [unboxed ST| exact CEIL| lia| exact MI| exact PC5| reflexivity| reflexivity| reflexivity
               | clear - AB16 RZ16; unbox AB16; unbox RZ16; Z.div_mod_to_equations; lia| lia| lia| unfold ablk; right; lia| lia| lia| lia| unboxed SH2|].
        clear SH2; unbox AB16; unbox RZ16; unbox S8; unbox TAL; unbox SP3; unbox ESA.
        unbox MU2; unbox MU5.
        assert (SUB2 : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp); (SA, SA + shlen (size_of_class c))]
                                [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                 (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)])
               by (intros xq (O1 & O2 & O3 & O4 & _); exact (conj O1 (conj O3 I))).
        assert (SUB5 : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp); (SA, SA + shlen (size_of_class c))]
                                [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                 (SA, SA + shlen (size_of_class c))])
               by (intros xq (O1 & O2 & O3 & _); exact (conj O1 (conj O3 I))).
        pose proof (munch_trans _ _ _ _ MU2 (munch_weaken _ _ _ _ SUB2 MU8)) as MU2'.
        pose proof (munch_trans _ _ _ _ MU5 (munch_weaken _ _ _ _ SUB5 MU8)) as MU5'.
        clear MU2 MU5 MU8 SUB2 SUB5.
        rename MU2' into MU2; rename MU5' into MU5.
        try clear ST.
        match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
        try rename MI0 into MI.
        (* the slot's shadow is all 0xfa *)
        match goal with H : rw_cells asegs _ (shad _) _ |- _ => rename H into SH2 end.
        rewrite SHU, SHG in SH2.
        pose proof (fill_merge _ _ _ _ _ SH1 SH2 SHR0 ltac:(lia)) as SHF.
        pose proof (fill_merge _ _ _ _ _ SHF SH3 ltac:(lia) ltac:(clear - FIT; lia)) as SHF'.
        clear SH1 SH2 SH3 SHF.
        replace (shlen (rz_size n) + granules n + (shlen (size_of_class c) - shlen (rz_size n) - granules n))
               with (shlen (size_of_class c)) in SHF' by lia.
        unfold fill_at in SHF'.
        rename SHF' into SHF.
        (* the thread's cells cross the slot's stores and PoisonShadow (MU5) *)
        unbox CTc; unbox USJ.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (CTc' : rw_cells asegs mm (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))])
                 by (eapply cells_frame; [exact CTc| exact MU5| exact WM|];
                     change (Z.of_nat (cells_size _)) with 8; cbn [disjoint_from]; unbox D2; unfold sclr, KLS in CX1;
                     clear - D2 CX1 CX2 CEIL LO ABF CR SP2 SHB SA0 SPR; lia);
               assert (USJ' : u64arr asegs mm (al_t L + 2800) sj)
                 by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJ| exact MU5| exact WM|]; rewrite LSJ;
                     change (Z.of_nat 46) with 46; cbn [disjoint_from]; unbox D3; unfold sclr, KLS in TT1;
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP2 SHB SA0 SPR; lia) end.
        clear CTc USJ MU5.
        rename CTc' into CTc; rename USJ' into USJ.
        (* GetCurrentThreadStats; MU8 again for the call *)
        box MU2.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp)] mm) as MU8 end.
        box ST.
        box AB16; box RZ16; box S8; box TAL; box SP3; box ESA.   (*               (   ): as at the PoisonShadow call *)
        step.                                   (* jal GetCurrentThreadStats *)
        call_sp (F_aalloc3.thread_stats_spec RNG (al_ctx L) (al_t L) lo);
               [unboxed ST| exact CEIL| lia| exact MI| reflexivity| exact TIc| exact TKc| exact T88| exact TSD| exact CTc
               | lia| lia| exact TIC| lia|].
        unbox AB16; unbox RZ16; unbox S8; unbox TAL; unbox SP3; unbox ESA.
        unbox MU2.
        assert (SUB2 : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp)]
                                [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                 (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)])
               by (intros xq (O1 & _); exact (conj O1 I)).
        pose proof (munch_trans _ _ _ _ MU2 (munch_weaken _ _ _ _ SUB2 MU8)) as MU2'.
        clear MU2 MU8 SUB2.
        rename MU2' into MU2.
        try clear ST.
        match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
        try rename MI0 into MI.
        (* thread_stats.real_frees++, really_freed += n *)
        lstep.                                  (* lhu a1,2(s1) *)
        lstep.                                  (* lwu a2,4(s1) *)
        aload USJ 6 (al_t L + 2800 + 48).       (* ld a3,48(a0) *)
        aload USJ 5 (al_t L + 2800 + 40).       (* ld a4,40(a0) *)
        zstep.                                  (* sll a1,a1,32 *)
        zstep.                                  (* or a1,a1,a2 *)
        rewrite ?Z.lor_0_l.
        zstep.                                  (* add a1,a1,a3 *)
        zstep.                                  (* add a4,a4,1 *)
        (* the slot's cells and ISB cross the two stores boxed (their separations from the thread are disjunctions) *)
        box BH; box BJ; box BP; box SHF; box ISB; box CB.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
               pose proof (munch_refl [(al_t L + 2800, al_t L + 3168)] mm) as MU6;
               pose proof (wmono_refl asegs mm) as WM6 end.
        astore USJ 5.                           (* sd a4,40(a0) *)
        astore USJ 6.                           (* sd a1,48(a0) *)
        unbox BH; unbox BJ; unbox BP; unbox SHF; unbox ISB; unbox CB.
        trc MU6 WM6 BH ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox D3;
               clear - D3 ABF CR SP2 RZ USZ GP; lia).
        trc MU6 WM6 BJ ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox D3;
               clear - D3 ABF CR SP2 RZ USZ GP; lia).
        trc MU6 WM6 BP ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox D3;
               clear - D3 ABF CR SP2 RZ USZ GP; lia).
        trc MU6 WM6 SHF ltac:(cbn [disjoint_from cells_size csize Nat.add]; unfold sclr, KLS in TT1;
               clear - TT1 SHB SA0 SHL; lia).
        trc MU6 WM6 ISB ltac:(cbn [disjoint_from cells_size csize Nat.add]; unfold iclr, AIMG_LO, AIMG_HI in TIC;
               clear - TIC; lia).
        trc MU6 WM6 CB ltac:(cbn [disjoint_from cells_size csize Nat.add]; clear - CBP CEIL LO TT2; lia).
        clear MU6 WM6.
        (* the tail: the slot is the primary's, so Deallocate on the thread's cache *)
        step; if_cases K8; zify_cond K8; [exfalso; lia|].     (* beqz s2 *)
        step.                                   (* ld a1,32(s3) *)
        step; if_cases K9; zify_cond K9; [exfalso; lia|].     (* bltu s2,a1 *)
        step.                                   (* add s4,a1,s4 *)
        step; if_cases K10; zify_cond K10; [exfalso; lia|].   (* bgeu s2,s4 *)
        step.                                   (* ld a0,0(s0) *)
        step.                                   (* sub a1,s2,a1 *)
        step.                                   (* sll a1,a1,27 *)
        step.                                   (* srl a2,a1,59 *)
        setreg 12 (Z_to_bv 64 c) ltac:(
               rewrite (unsigned_lit AB) by lia; rewrite (unsigned_lit SB) by lia; rewrite (unsigned_lit (AB - SB)) by lia;
               rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 27) with 134217728;
               rewrite unsigned_lit by lia; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 59) with 576460752303423488;
               f_equal; rewrite ABE; clear - KS KK SPOS CR;
               replace ((SB + c * 4294967296 + kk * size_of_class c - SB) * 134217728)
                 with (kk * size_of_class c * 134217728 + c * 576460752303423488) by ring;
               rewrite Z.div_add by lia; rewrite Z.div_small by nia; lia).
        step.                                   (* auipc a1 *)
        step.                                   (* add a1,a1,1704: the allocator *)
        step.                                   (* mv a3,s2 *)
        do 6 step.                              (* the callee-saved reloads *)
        step.                                   (* add sp,sp,48 *)
        step.                                   (* j Deallocate *)
        release_frame FR ST (bv_unsigned sp).
        ihere.
        cbn [recycle_chunk].
        (* ---- the layout facts the end needs: the class's free array above the slot, its shadow above the slot's ---- *)
        unbox LCC; unbox LFR; unbox MC0; unbox MCB; unbox MFA1; unbox MFA2; unbox MFA3; unbox D1; unbox D2; unbox D3.
        assert (FA0 : SB + c * 4294967296 + 3758096384 = afreearr L c)
               by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; rewrite <- ESB; reflexivity).
        assert (FA1 : AB + size_of_class c <= afreearr L c) by (rewrite <- FA0; clear - ABE SLB MUB; lia).
        assert (FA2 : afreearr L c + K_FREEARR_MAX <= SB + 137438953472)
               by (rewrite <- FA0; unfold K_FREEARR_MAX; clear - CR; lia).
        assert (AFM8 : afreearr L c mod 8 = 0) by (rewrite <- FA0; clear - SP3; lia).
        assert (FS1 : SA + shlen (size_of_class c) <= shad (afreearr L c))
               by (rewrite ESA, <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; apply shad_sep; [exact FA1| clear - AB16; lia]).
        assert (FS2 : shad (afreearr L c) + shlen K_FREEARR_MAX <= 17594333495296)
               by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div; clear - FA2 SP2 ATHI AFM8; unfold K_FREEARR_MAX, ASHOFF in *;
                   Z.div_mod_to_equations; lia).
        assert (MF8 : c_mapped_free_array (get_cls st c) mod 8 = 0) by (unfold K_FREEARR_MAP in MFA2; clear - MFA2; lia).
        assert (AZE1 : shad (afreearr L c + c_mapped_free_array (get_cls st c))
                            = shad (afreearr L c) + shlen (c_mapped_free_array (get_cls st c)))
               by (apply shad_add_shlen; exact AFM8).
        assert (AZE2 : shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))
                            = shlen K_FREEARR_MAX - shlen (c_mapped_free_array (get_cls st c)))
               by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - MF8; Z.div_mod_to_equations; lia).
        assert (SMX : 0 <= shlen (c_mapped_free_array (get_cls st c)) <= shlen K_FREEARR_MAX)
               by (rewrite !shlen_div; unfold K_FREEARR_MAX in *; clear - MFA1; Z.div_mod_to_equations; lia).
        assert (NF4 : 0 <= 4 * c_num_freed (get_cls st c) <= K_FREEARR_MAX)
               by (clear - LFR MFA3 MC0; lia).
        unfold sclr, KLS in CX1, TT1.
        (* ---- the representation at the end memory: MU2 (frame, slot, slot shadow, stats words) ---- *)
        lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (ACC' : acache_cells L st (ARecycleS.x_busy_set X rest) mm c)
                 by (eapply (acache_cells_frame L _ m mm MU2 WM st st X (ARecycleS.x_busy_set X rest) c ACC);
                     [reflexivity| reflexivity| reflexivity|];
                     unfold acache_addr; cbn [disjoint_from];
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP2 SHB SA0 SHL; lia);
               assert (STJ' : exists stj, rw_cells asegs mm (acache_addr L 0 + 2576) [C8 stj])
                 by (unbox STJ; destruct STJ as [stj STJ]; exists stj;
                     eapply cells_frame; [exact STJ| exact MU2| exact WM|];
                     change (Z.of_nat (cells_size _)) with 8; unfold acache_addr; cbn [disjoint_from];
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP2 SHB SA0 SHL; lia);
               assert (M3' : F_aensure.m3_cells L mm)
                 by (eapply (F_aensure.m3_cells_frame L m mm _ M3 MU2 WM);
                     unfold iclr, AIMG_HI, AIMG_LO in *;
                     repeat (apply Forall_cons; [cbn [fst snd]; split;
                       clear - D1 D2 CX1 CX2 TT2 TIC AIC CEIL LO ABF CR SP1 SP2 SHB SA0 SHL; lia|]);
                     apply Forall_nil);
               assert (REG' : aregion_cells L st mm c)
                 by (eapply (aregion_cells_frame L _ m mm MU2 WM st st c REG); [reflexivity| reflexivity| reflexivity
                     | reflexivity|]; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; rewrite <- ESB;
                     change (2^37) with 137438953472; cbn [disjoint_from];
                     clear - D3 TT2 CEIL LO ABF CR SP1 SP2 SHB SA0 SHL; lia);
               assert (FA' : afreearray L st (ARecycleS.x_busy_set X rest) mm c)
                 by (unfold afreearray in FA |- *; cbv zeta in FA |- *; unfold ARecycleS.x_busy_set; cbn [x_cls]; destruct FA as (FAa & FAb & FAc);
                     split; [| split];
                     [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact FAa| exact MU2| exact WM|]; rewrite length_map, LFR
                     | eapply junk_frame; [exact FAb| exact MU2| exact WM|]; intros _
                     | eapply junk_frame; [exact FAc| exact MU2| exact WM|]; intros _ ];
                     cbn [disjoint_from];
                     clear - D3 TT1 TT2 CEIL LO ABF CR SP1 SP2 SHB SA0 SHL FA1 FA2 FA0 FS1 FS2 NF4 MFA1 SMX;
                     unfold K_FREEARR_MAX in *; lia);
               assert (AZ' : azero mm (shad (afreearr L c + c_mapped_free_array (get_cls st c)))
                                     (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))))
                 by (eapply azero_frame; [exact AZ| exact MU2| exact WM|]; intros _; rewrite AZE1, AZE2;
                     cbn [disjoint_from];
                     clear - TT1 TT2 CEIL LO ABF CR SP1 SP2 SHB SA0 SHL FA1 FA2 FS1 FS2 SMX; lia) end.
        (* ---- the slot (junk) and its shadow (all 0xfa) at the end memory, and their separation from W6's writes ---- *)
        lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (JK : junk_at mm AB (size_of_class c))
                 by (pose proof (junk_of_cells _ _ _ BH) as BH0; change (Z.of_nat (cells_size _)) with 16 in BH0;
                     replace (AB + rz_size n - 16) with (AB + (rz_size n - 16)) in BH0 by lia;
                     assert (BP0 : junk_at mm AB (rz_size n - 16)) by (exists bsP; exact BP);
                     pose proof (junk_merge _ _ _ _ BP0 BH0 ltac:(lia) ltac:(lia)) as J1;
                     replace (rz_size n - 16 + 16) with (rz_size n) in J1 by lia;
                     assert (BJ0 : junk_at mm (AB + rz_size n) (size_of_class c - rz_size n)) by (exists bsJ; exact BJ);
                     pose proof (junk_merge _ _ _ _ J1 BJ0 ltac:(lia) ltac:(lia)) as J2;
                     replace (rz_size n + (size_of_class c - rz_size n)) with (size_of_class c) in J2 by lia;
                     exact J2) end.
        assert (DIS : disjoint_from (ARecycleS.lcd_W L c sp ARecycleS.LCD_STK) AB (size_of_class c))
               by (unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr, aregion_info, ARI_STRIDE,
                     K_SPACE_SIZE; rewrite <- ESB; change (2^37) with 137438953472; cbn [disjoint_from];
                   clear - D3 TT2 CEIL LO ABF CR SP1 SP2 FA1 FA2 FS2 SHB SA0 SHL; lia).
        assert (DSH : disjoint_from (ARecycleS.lcd_W L c sp ARecycleS.LCD_STK) SA (shlen (size_of_class c)))
               by (unfold ARecycleS.lcd_W, ARecycleS.LCD_STK, ARecycleS.RTA_STK, acache_addr, aregion_info, ARI_STRIDE,
                     K_SPACE_SIZE; rewrite <- ESB; change (2^37) with 137438953472; cbn [disjoint_from];
                   clear - TT1 TT2 CEIL LO ABF CR SP1 SP2 FA0 FA1 FA2 FS1 FS2 SHB SA0 SHL; lia).
        assert (SUBA : sub_fp [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                                    (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)]
                            ((AB, AB + size_of_class c) :: (SA, SA + shlen (size_of_class c))
                             :: ARecycleS.lcd_W L c sp ARecycleS.QCR_STK))
               by (intros xq OK; unfold ARecycleS.lcd_W in OK;
                   destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & _);
                   exact (conj O3 (conj O1 (conj O2 (conj O9 I))))).
        assert (SUBB : sub_fp (ARecycleS.lcd_W L c sp ARecycleS.LCD_STK)
                            ((AB, AB + size_of_class c) :: (SA, SA + shlen (size_of_class c))
                             :: ARecycleS.lcd_W L c sp ARecycleS.QCR_STK))
               by (intros xq OK; unfold ARecycleS.lcd_W in OK |- *;
                   destruct OK as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & _);
                   refine (conj _ (conj O4 (conj O5 (conj O6 (conj O7 (conj O8 (conj O9 I)))))));
                   unfold ARecycleS.QCR_STK, ARecycleS.LCD_STK, ARecycleS.RTA_STK in *; clear - O3; lia).
        (* W6 on the thread's cache, the chunk's slot and the busy list without it *)
        eapply (LCD RNG R k Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ L st
                       (ARecycleS.x_busy_set X rest) c kk lo _);
               [unfold K_FREEARR_OFF; clear - SLB MUB; lia
               | exact ST| exact CEIL| unfold ARecycleS.LCD_STK, ARecycleS.RTA_STK; lia| exact MI| reflexivity
               | reflexivity| reflexivity| reflexivity| rewrite EAB; reflexivity| exact KK| idtac| exact RSTK| idtac].
        (* lcd_pre at the end memory *)
        try (lazymatch goal with |- ARecycleS.lcd_pre _ _ _ _ _ _ _ => idtac end;
               unfold ARecycleS.lcd_pre; cbv zeta; unfold aregion_info, ARI_STRIDE;
               unfold K_NUM_CLASSES, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, AIMG_HI, sclr, KLS; rewrite <- ESB;
               change (2^37) with 137438953472;
               repeat (lazymatch goal with |- _ /\ _ => split end);
               first [assumption | exact USJ | (rewrite ?upd_length; exact LSJ) | (clear - CR MFA1; lia)]).
        (* the continuation: KONT, the slot and its shadow carried across W6's writes *)
        intros st' X' RNG' m' y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 FP EST LR LRB MUL WML MIL STL M3L.
        eapply KONT; [exact FP| exact EST| exact LR| exact LRB
               | eapply junk_frame; [exact JK| exact MUL| exact WML| intros _; exact DIS]
               | unfold slot_shadow_bytes; eapply fill_frame; [exact SHF| exact MUL| exact WML| intros _; exact DSH]
               | eapply munch_trans; [eapply munch_weaken; [exact SUBA| exact MU2]| eapply munch_weaken; [exact SUBB| exact MUL]]
               | eapply wmono_trans; [exact WM| exact WML]
               | exact MIL| exact STL| exact M3L].
  Qed.

  Theorem qcrp_spec : ARecycleS.qcrp_stmtA.
  Proof.
    unfold ARecycleS.qcrp_stmtA. intros until sj. cbv zeta.
    intros CBP RCB SLB MUB NB ST CEIL LO MI TP E0 E1 CB QS PB KK BUSY SHS INST PRE RSTK RSL RSH KONT.
    subst a0 a1 tp. unfold ARecycleS.QCR_STK, ARecycleS.LCD_STK, ARecycleS.RTA_STK in LO.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    unfold aslot_busy in BUSY. rewrite QS in BUSY. cbv zeta in BUSY.
    destruct BUSY as (BM & (stb & Estb & BH) & BJ). cbn in Estb. injection Estb as <-.
    (* the header's second byte as a byte value (the state CAS reads the header's first word) *)
    assert (EB1 : Z_to_bv 8 (xb_b1 b) = Z_to_bv 8 (xb_b1 b mod 256)).
    { apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
      rewrite Z.mod_mod by lia. reflexivity. }
    rewrite EB1 in BH. clear EB1.
    pose proof (Z.mod_pos_bound (xb_b1 b) 256 ltac:(lia)) as B1R.
    remember (xb_b1 b mod 256) as b1 eqn:Eb1. clear Eb1.
    unfold ARecycleS.lcd_pre in PRE. cbv zeta in PRE.
    destruct PRE as (CI & CR & ACC & LCC & MC0 & MCB & STJ & M3 & REG & FA & LFR & USJ & LSJ & AZ & SBE & MFA1 & NFM & MFA2 & MFA3
                     & SP1 & SP2 & SP3 & CX1 & CX2 & TT1 & TT2 & D1 & D2 & D3 & RIMG & RCTX & RTT & RRI & RFA & AIC & TIC & TAL).
    destruct INST as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56).
    unfold xb_hdr, xb_user, xb_alloc in *.
    set (c := xb_class b) in *. set (kk := xb_slot b) in *. set (n := xb_n b) in *.
    pose proof REG as (RG0 & RG1 & RGJ1 & RG68 & RGJ2). clear RG0 RGJ1 RG68 RGJ2.
    pose proof M3 as (PCc & RCc & TIc & TKc & T88 & TSD & CTc & ISB & IREL & ISE & IPRE). clear RCc IREL IPRE.
    (* the thread's cells cross the slot's stores boxed (their separations from the slot are disjunctions); MU5 *)
    box STJ. box CTc. box USJ.
    clear I32 I48 I64 I72 I112 I680 I984 I40 I56.
    box D1. box D2. box D3. pose proof TIC as T4096. unfold iclr in T4096. destruct T4096 as [T4096 _].
    unfold aregion_info, ARI_STRIDE in RG1, RRI.
    unfold AINSTANCE, AIMG_HI, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, K_NUM_CLASSES, ATP88, ATSD in *.
    change (2^37) with 137438953472 in *.
    assert (ABF : al_space_beg L + c * 4294967296 <= aslot_addr L c kk /\
                  aslot_addr L c kk + size_of_class c <= al_space_beg L + c * 4294967296 + 3758096384).
    { unfold aslot_addr, aregion, K_REGION. change (2^32) with 4294967296. unfold K_FREEARR_OFF in MUB.
      pose proof (size_pos c ltac:(lia)). nia. }
    assert (RZ : 16 <= rz_size n <= 2048).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by (pose proof (rz_log_range n); lia).
      pose proof (rz_log_range n) as RL.
      assert (1 <= 2 ^ rz_log n <= 128).
      { split; [apply (Z.pow_le_mono_r 2 0); lia| change 128 with (2 ^ 7); apply Z.pow_le_mono_r; lia]. }
      lia. }
    (* the slot's shadow lies below the space (SP1) *)
    assert (SHB : aslot_addr L c kk / 8 + ASHOFF + shlen (size_of_class c) <= 17594333495296).
    { unfold shlen. rewrite Z.shiftr_div_pow2 by lia. unfold ASHOFF.
      pose proof (size_pos c ltac:(lia)) as SPOS. clear - ABF CR SP1 SP2 ATLO ATHI SPOS. Z.div_mod_to_equations. lia. }
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div in SHS, RSH, KONT.
    pose proof (size_pos c ltac:(lia)) as SPOS.
    assert (SHL : 0 <= shlen (size_of_class c)) by (unfold shlen; apply Z.shiftr_nonneg; lia).
    assert (SA0 : 2147450880 <= aslot_addr L c kk / 8 + ASHOFF)
      by (unfold ASHOFF; assert (0 <= aslot_addr L c kk / 8) by (apply Z.div_pos; lia); lia).
    remember (aslot_addr L c kk / 8 + ASHOFF) as SA eqn:ESA.
    assert (ABE : aslot_addr L c kk = al_space_beg L + c * 4294967296 + kk * size_of_class c)
      by (unfold aslot_addr, aregion, K_REGION; reflexivity).
    unfold K_FREEARR_OFF in MUB.
    assert (KS : kk * size_of_class c + size_of_class c <= 3758096384) by nia.
    (* the chunk fits its slot: the shadow cell's length *)
    assert (FIT : shlen (rz_size n) + granules n <= shlen (size_of_class c)).
    { pose proof SHS as [[WF _] _]. cbn [cells_wf] in WF. destruct WF as [WF _].
      unfold slot_shadow_bytes in WF. cbv beta iota zeta in WF. rewrite QS in WF. cbv iota in WF.
      cbn [cell_wf] in WF. change (xb_n b) with n in WF.
      rewrite !length_app, !repeat_length in WF.
      assert (0 <= shlen (rz_size n)) by (unfold shlen; apply Z.shiftr_nonneg; lia).
      assert (0 <= granules n) by (unfold granules, shlen; apply Z.shiftr_nonneg; lia).
      lia. }
    assert (S8 : size_of_class c mod 16 = 0).
    { unfold size_of_class. destruct (Z.leb_spec c 16); [lia|]. destruct (c =? 31); [reflexivity|].
      assert (CC : c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26
                   \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
      repeat destruct CC as [CC|CC]; rewrite CC; vm_compute; reflexivity. }
    assert (S32 : 32 <= size_of_class c).
    { unfold size_of_class. destruct (Z.leb_spec c 16); [lia|]. destruct (c =? 31); [lia|].
      assert (CC : c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26
                   \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
      repeat destruct CC as [CC|CC]; rewrite CC; vm_compute; discriminate. }
    assert (RZ16 : rz_size n mod 16 = 0).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by (pose proof (rz_log_range n); lia).
      rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
    remember (aslot_addr L c kk) as AB eqn:EAB.
    remember (al_space_beg L) as SB eqn:ESB.
    assert (AB16 : AB mod 16 = 0).
    { rewrite ABE. clear - SP3 S8. apply (proj2 (Z.mod_divide _ 16 ltac:(lia))).
      apply (proj1 (Z.mod_divide _ 65536 ltac:(lia))) in SP3. apply (proj1 (Z.mod_divide _ 16 ltac:(lia))) in S8.
      destruct SP3 as [q Hq]. destruct S8 as [s Hs]. exists (q * 4096 + c * 268435456 + kk * s). rewrite Hq, Hs. ring. }
    (* the user granules: PoisonShadow's size is 8 * granules n, its shadow the slot shadow's middle *)
    assert (GP : 1 <= granules n).
    { unfold granules, shlen. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. clear - NB. Z.div_mod_to_equations. lia. }
    assert (SHR0 : 0 <= shlen (rz_size n)) by (unfold shlen; apply Z.shiftr_nonneg; lia).
    assert (SHG : shlen (8 * granules n) = granules n).
    { unfold shlen at 1. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
    assert (SHU : shad (AB + rz_size n) = SA + shlen (rz_size n)).
    { rewrite shad_add_shlen by (clear - AB16; Z.div_mod_to_equations; lia). rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. rewrite ESA. reflexivity. }
    assert (USZ : rz_size n + 8 * granules n <= size_of_class c).
    { pose proof FIT as F'. rewrite !shlen_div in F'. clear - F' S8 RZ16 RZ. Z.div_mod_to_equations. lia. }
    word_range sp SPR.
    iprefix.
    change (48 + (48 + 64 + 1024)) with 1184 in LO.
    (* MU2: every write of the walk (the composite facts cross it at the end, and it weakens to the continuation's
       footprint); MU3: the frame alone, until the slot's own cells are read off BM / BJ at the beq; MU5: the frame,
       the slot and its shadow, until the thread's boxed cells cross it after PoisonShadow *)
    pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                            (SA, SA + shlen (size_of_class c)); (al_t L + 2800, al_t L + 3168)] m) as MU2.
    pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp)] m) as MU3.
    pose proof (munch_refl [(bv_unsigned sp - 1184, bv_unsigned sp); (AB, AB + size_of_class c);
                            (SA, SA + shlen (size_of_class c))] m) as MU5.
    pose proof (wmono_refl asegs m) as WM.
    carve_frame 48%nat ST.
    step. step. step. step. step. step. step.   (*               (   ): the 11-15 do 7 step as 7 sentences *)
    do 4 step.
    do 3 step.
    (step; if_cases K0; zify_cond K0). { exfalso. lia. }
    step.
    step. if_cases K1; zify_cond K1. { exfalso. lia. }
    step.
    setreg 14 (Z_to_bv 64 (AB + rz_size n - 16 - SB)) ltac:(rewrite !unsigned_lit by lia; reflexivity).
    step.
    setreg 13 (Z_to_bv 64 c) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftr_div_pow2 by lia; f_equal;
      rewrite ABE; replace (SB + c * 4294967296 + kk * size_of_class c + rz_size n - 16 - SB)
        with (c * 2 ^ 32 + (kk * size_of_class c + rz_size n - 16)) by lia;
      rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
    step.
    setreg 12 (Z_to_bv 64 c) ltac:(rewrite unsigned_lit by lia; f_equal; change 31 with (Z.ones 5);
      rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
    (* the three size computations meet at [a1115] with a5 = the class size *)
    match goal with |- evtF ?segs ?RN ?QQ (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
      assert (K924 : forall a5' a6' a7' : word, a5' = Z_to_bv 64 (size_of_class c) ->
                evtF segs RN QQ (MS (bvmap_set 17 a7' (bvmap_set 16 a6' (bvmap_set 15 a5' R))) FF (Z_to_bv 64 (AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE + 0xb0)) fcc rv mm ro))
    end.
    { intros a5' a6' a7' E5. subst a5'.
      assert (RZS : rz_size n - 16 < size_of_class c).
      { unfold shlen in FIT. rewrite !Z.shiftr_div_pow2 in FIT by lia. unfold granules, shlen in FIT.
        rewrite Z.shiftr_div_pow2 in FIT by lia. clear - FIT S8 RZ NB. Z.div_mod_to_equations. lia. }
      assert (KB : 0 <= kk < 2 ^ 31) by (clear - KS S32 KK; nia).
      assert (KX : 0 <= kk * 4294967296 < 2 ^ 64) by (clear - KB; nia).
      assert (KSP : 0 <= kk * size_of_class c) by (clear - KK SPOS; nia).
      assert (DIVK : ((AB + rz_size n - 16 - SB) mod 2 ^ 32) / size_of_class c = kk).
      { rewrite ABE. clear - KS SPOS KK KB RZ RZS.
        replace (SB + c * 4294967296 + kk * size_of_class c + rz_size n - 16 - SB)
          with ((kk * size_of_class c + rz_size n - 16) + c * 2 ^ 32) by lia.
        rewrite Z.mod_add by lia. rewrite Z.mod_small by nia.
        symmetry. apply Z.div_unique with (r := rz_size n - 16); [left; lia| nia]. }
      step.
      setreg 14 (Z_to_bv 64 kk) ltac:(symmetry; apply v_divuw_lit; [lia| lia| exact DIVK| exact KB]).
      step.                                        (* sll a3,a3,32 *)
      setreg 13 (Z_to_bv 64 (c * 4294967296)) ltac:(rewrite unsigned_lit by lia; f_equal; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
      step.                                        (* ld a6,48(s3): the space end *)
      step.                                        (* sll a2,a2,7 *)
      setreg 12 (Z_to_bv 64 (c * 128)) ltac:(rewrite unsigned_lit by lia; f_equal; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
      step.                                        (* sll a4,a4,32 *)
      setreg 14 (Z_to_bv 64 (kk * 4294967296)) ltac:(rewrite unsigned_lit by lia; f_equal; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
      step.                                        (* add a3,a3,a0 *)
      step.                                        (* add a2,a6,a2: the region info *)
      step. clear RG1.                             (* ld a2,48(a2): mapped_user *)
      step.                                 (* srl a4,a4,32 *)
      setreg 14 (Z_to_bv 64 kk) ltac:(rewrite unsigned_lit by lia; f_equal; rewrite Z.shiftr_div_pow2 by lia;
        change (2 ^ 32) with 4294967296; rewrite Z.div_mul by lia; reflexivity).
      step.                                        (* mul a4,a5,a4 *)
      setreg 14 (Z_to_bv 64 (kk * size_of_class c)) ltac:(rewrite ?unsigned_lit by lia; f_equal; ring).
      step.                                        (* add a5,a4,a5 *)
      setreg 15 (Z_to_bv 64 ((kk + 1) * size_of_class c)) ltac:(rewrite ?unsigned_lit by lia; f_equal; ring).
      step.                                        (* sltu a2,a2,a5: the slot is mapped *)
      setreg 12 (Z_to_bv 64 0) ltac:(rewrite v_sltu_b2z; rewrite !unsigned_lit by lia;
        destruct (Z.ltb_spec (c_mapped_user (get_cls st c)) ((kk + 1) * size_of_class c)); [lia| reflexivity]).
      step.                                        (* add a3,a3,a4 *)
      setreg 13 (Z_to_bv 64 AB) ltac:(rewrite ?unsigned_lit by lia; f_equal; rewrite ABE; ring).
      step.                                        (* add a2,a2,-1 *)
      step.                                        (* and s2,a2,a3: s2 = the slot *)
      setreg 18 (Z_to_bv 64 AB) ltac:(rewrite unsigned_lit by lia; rewrite land_ones_l by lia; reflexivity).
      step. if_cases K5; zify_cond K5. { exfalso. lia. }      (* bltu s2,a0 *)
      step. if_cases K6; zify_cond K6. { exfalso. lia. }      (* bgeu s2,a1 *)
      step. if_cases K7; zify_cond K7.                        (* beq s2,s1 *)
      { exact (qcrp_branch1 RNG R k Q ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st X b rest CBO lo sj CBP RCB SLB MUB NB CEIL LO m1 MI CB QS PB KK AB EAB BM b1 BH BJ SA ESA SHS CI CR ACC LCC MC0 MCB STJ M3 REG FA LFR USJ LSJ AZ SB ESB SBE MFA1 NFM MFA2 MFA3 SP1 SP2 SP3 CX1 CX2 TT1 TT2 D1 D2 D3 RIMG RCTX RTT RRI RFA AIC TIC TAL RSTK RSL RSH KONT B1R PCc TIc TKc T88 TSD CTc ISB ISE T4096 ABF RZ SHB SPOS SHL SA0 ABE KS FIT S8 S32 RZ16 AB16 GP SHR0 SHG SHU USZ SPR MU2 MU3 MU5 WM ST junk FR K0 K1 a6' a7' RZS KB KX KSP DIVK K5 K6 K7). }
      { exact (qcrp_branch2 RNG R k Q ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L st X b rest CBO lo sj CBP RCB SLB MUB NB CEIL LO m1 MI CB QS PB KK AB EAB BM b1 BH BJ SA ESA SHS CI CR ACC LCC MC0 MCB STJ M3 REG FA LFR USJ LSJ AZ SB ESB SBE MFA1 NFM MFA2 MFA3 SP1 SP2 SP3 CX1 CX2 TT1 TT2 D1 D2 D3 RIMG RCTX RTT RRI RFA AIC TIC TAL RSTK RSL RSH KONT B1R PCc TIc TKc T88 TSD CTc ISB ISE T4096 ABF RZ SHB SPOS SHL SA0 ABE KS FIT S8 S32 RZ16 AB16 GP SHR0 SHG SHU USZ SPR MU2 MU3 MU5 WM ST junk FR K0 K1 a6' a7' RZS KB KX KSP DIVK K5 K6 K7). }
      }
    step.
    step. if_cases K2; zify_cond K2.
    { (* c = 31 *) do 2 step. eapply K924. rewrite K2. reflexivity. }
    step.
    step. if_cases K3; zify_cond K3.
    { (* 17 <= c *) do 9 step. eapply K924.
      assert (CC : c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26
                   \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30) by lia.
      repeat destruct CC as [CC|CC]; rewrite CC; vm_compute; reflexivity. }
    step. if_cases K4; zify_cond K4; [exfalso; lia|].
    do 2 step. eapply K924.
    unfold size_of_class. destruct (Z.leb_spec c 16); [|lia]. rewrite unsigned_lit by lia.
    rewrite Z.shiftl_mul_pow2 by lia. f_equal. lia.
  Qed.
End W5p.
End CANSEC1.
