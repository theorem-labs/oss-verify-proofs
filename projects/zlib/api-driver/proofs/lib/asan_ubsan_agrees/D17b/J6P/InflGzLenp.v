(*         (P2-C,           ): the P twin of                 (      , E12). inflate's LENGTH arm on gzip / auto-detect
   streams on the dsl plain image. P shares LENGTH's code with CHECK's tail: + 0x42c reads wrap into a3 and jumps to
   + 0x1058, where CHECK also falls through with a3 = wrap (len_entry). From + 0x1058 (x13 = wrap):
   - length_f0_j: wrap <> 0, flags = 0: + 0x1d40 .. + 0x1d50, mode := DONE, ret := Z_STREAM_END, to the leave.
   - length_gz_j: wrap <> 0, flags <> 0: NEEDBITS 32 (loop at + 0x1070, exit + 0x10a8, dry leave through + 0x1b70; the
     loop updates have / hold / bits / next in their own registers, a4 a bits copy, a3 keeps wrap), then if wrap & 4 the
     4 bytes are compared with total & 0xffffffff: BAD (+ 0x1428, to the dispatch) or DONE (+ 0x1d48, to the leave).
   length_f0 / length_gz are the same from the arm's entry + 0x42c. LFIX holds throughout. *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::=
   idtac (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   ob_* / arm_symexP_open / arm_symex_open, the form of          's Ifw1         ;                  (a)); fb goals by
   ob_fbq (context-free closers first); Section lemmas pinned Proof using (their arity as built in      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*      (           , the method of          's Ifw1         ): SymEx2Tac.symex with its five side-condition assertions left
   OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence.
   ob_sc .. ob_sok are the tactics symex runs in those assert branches, word for word; a caller proves them in separate
   sentences, last goal first. arm_symexP_open / arm_symex_open are InflArmLib6p.arm_symexP / arm_symex word for word over
   symex_open. The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* ob_sok_a / ob_sok_b0 / ob_sok_b: ob_sok in parts (         's Ifw1 split; b0 = b up to its lia steps). ob_fbq: ob_fb with
   two context-free closers tried first (SymEx2Tac.F0 is the constant 0; famA's bmod / hmod / wmod ranges, the lemmas
   InflArmLib6p.fam_side applies); without them each such goal paid several failing whole-context lia calls before
   arm_side's fam_side closed it (InflHdHd3p: 4.3 s -> under 0.8 s per run). *)
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b0 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_fbq :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; cbv [F0]; split; [apply Z.le_refl | reflexivity]);
  try (intros; cbn [famA]; first [ apply bmod_range | apply hmod_range | apply wmod_range ]);
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP_open arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the model (verbatim from J6U/InflGzLen) *)
Lemma arm_LENGTH_run0 : forall s c r, is_wrap s <> 0 -> is_flags s = 0 ->
  arm_LENGTH (mkW s c r) = ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END)).
Proof using.
  intros s c r Hw Hf. unfold arm_LENGTH. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hw), Hf.
  change (negb false && negb (0 =? 0)) with false.
  mstep1 (@aret_eq bool). mstep1 set_mode_eq. unfold arm_DONE. mstep1 ur_eq. rewrite aleave_eq. reflexivity.
Qed.

Definition length_B (w1 : iw) : ares unit :=
  let s := w_s w1 in let c := w_c w1 in let r := w_r w1 in
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r =? Z.land (is_total s) 4294967295)
  then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_length_check) r)
  else ALeave (mkW (iset_mode s DONE) c (irset_ret (irset_bits (irset_hold r 0) 0) Z_STREAM_END)).

Lemma arm_LENGTH_rungz : forall s c r c1 r1, is_wrap s <> 0 -> is_flags s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c1 r1) ->
  arm_LENGTH (mkW s c r) = length_B (mkW s c1 r1).
Proof using.
  intros s c r c1 r1 Hw Hf HN. unfold arm_LENGTH. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hf). cbn [negb andb].
  rewrite abind_run. rewrite abind_run, HN. mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state).
  unfold length_B. cbn [w_s w_c w_r].
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_total s) 4294967295)).
  - mstep1 go_bad_eq. rewrite aret_eq. cbv iota. rewrite aret_eq. reflexivity.
  - mstep1 INITBITS_eq. rewrite aret_eq. cbv iota. mstep1 set_mode_eq. unfold arm_DONE. mstep1 ur_eq. rewrite aleave_eq. reflexivity.
Qed.

Lemma arm_LENGTH_leavegz : forall s c r w1, is_wrap s <> 0 -> is_flags s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ALeave w1 -> arm_LENGTH (mkW s c r) = ALeave w1.
Proof using.
  intros s c r w1 Hw Hf HN. unfold arm_LENGTH. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hf). cbn [negb andb].
  rewrite abind_run. rewrite abind_run, HN. reflexivity.
Qed.

(** the low 4 bytes of an 8-byte cell (the trailer check reads total with lwu) *)
Lemma cell_lo4g : forall mem a v, cell DPImg.psegs mem a 8 v -> cell DPImg.psegs mem a 4 v.
Proof using.
  intros mem a v H. unfold cell in *.
  rewrite (rdn_firstn DPImg.psegs mem 8 (zw a) _ 4 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity.
Qed.

(** the loop's stops: its head + 0x1070 and exit + 0x10a8 *)
Definition ilLn : cfg := ilSx [(addr! (AddrP.f_inflate + 0x1068)); (addr! (AddrP.f_inflate + 0x10a0))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section LenLoop.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable wv : Z.   (* the wrap value, held in a3 through the loop *)

  (** at + 0x1070: a3 = wrap, a4 = bits *)
  Definition GLS (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 13 = zw wv /\ getr R 14 = zw (ir_bits r) /\ getr R 27 = zw (cv_I0 v + ir_next r).
  (** at + 0x10a8: s11 = s10 = next pointer *)
  Definition GLE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ LVR v r R /\ getr R 13 = zw wv /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 26 = zw (cv_I0 v + ir_next r).

  Ltac open_gls HJ :=
    let X := fresh in pose proof HJ as X; unfold GLS, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G13 & G14 & G26); open_fix HF.

  Definition gls_xpins : list (Z * expr) := [(13, EVar 45%nat); (14, EVar 41%nat)].

  Ltac gls_close HR Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 :=
    let Q9 := fresh in let Q22 := fresh in let Q23 := fresh in let Q14 := fresh in let Q26 := fresh in let Q27 := fresh in
    symex_reg HR (18%bv : reg) as Q9; symex_reg HR (23%bv : reg) as Q22; symex_reg HR (24%bv : reg) as Q23;
    symex_reg HR (14%bv : reg) as Q14; symex_reg HR (27%bv : reg) as Q26; symex_reg HR (26%bv : reg) as Q27;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold GLS, GLE, LVR, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ apply (LFIX_frame v _ _ _ HF Hfr); reflexivity
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q9; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q22; f_equal; lia
          | rewrite Q23; rewrite ?szwrap32_small by (clear - Rbits Hb; lia); f_equal; lia
          | rewrite Q14; rewrite ?szwrap32_small by (clear - Rbits Hb; lia); f_equal; lia
          | rewrite Q26; f_equal; lia
          | rewrite Q27; f_equal; lia
          | match goal with |- ?G => idtac "GLS LEFT" G end ].

  Lemma length_step_H : 0 <= wv < 8 -> forall s c r R M,
    LMEM v (mkW s c r) M -> GLS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 32 -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom)
               /\ GLS c (pull1 c r) R1.
  Proof using C.
    intros WV s c r R M HM HJ RI CI Hb Hh. open_gls HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    arm_symex_open ilLn 16%nat [false; true] (@nil (option expr)) gls_xpins [(45%nat, 8)] v r [wv] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "GLH LEFT" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    gls_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.

  Lemma length_step_E : 0 <= wv < 8 -> forall s c r R M,
    LMEM v (mkW s c r) M -> GLS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 32 -> 32 <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom)
               /\ GLE c (pull1 c r) R1.
  Proof using C.
    intros WV s c r R M HM HJ RI CI Hb Hb8 Hh. open_gls HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    arm_symex_open ilLn 16%nat [false; false] (@nil (option expr)) gls_xpins [(45%nat, 8)] v r [wv] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "GLE LEFT" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    gls_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.

  (** no input left: + 0x1b70 (ret reloaded) and the leave *)
  Lemma length_dry : 0 <= wv < 8 -> forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> GLS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 32 -> ir_have r = 0 ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof using C.
    intros WV s c r R M HM HRC HJ RI CI Hb Hh. open_gls HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    arm_symex_open ilLn 8%nat [true] [RVal (EVar 46%nat)] gls_xpins [(45%nat, 8); (46%nat, 2 ^ 64)] v r
      [wv; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "GLDRY LEFT" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (9%bv : reg) as G8'. symex_reg HR1 (27%bv : reg) as G26'.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr; first [exact G26' | rewrite G8'; apply zw_neg_mod].
  Qed.
End LenLoop.

Section LenArm.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_gle HJ :=
    let X := fresh in pose proof HJ as X; unfold GLE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G13 & G26 & G27); open_fix HF.

  (** + 0x42c .. + 0x1058: a3 := wrap *)
  Lemma len_entry : forall s c r R M,
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom)
               /\ LFIX v R1 /\ LVARS v (mkW s c r) R1 /\ getr R1 13 = zw (is_wrap s).
  Proof using C.
    intros s c r R M HM HF HV RI Hw.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16.
    arm_symex_open (ilSx [] []) 4%nat (@nil bool) [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "LEN0 LEFT" G end.
    exists R1. split; [by_run Hms|]. symex_reg HR1 (13%bv : reg) as Q13.
    split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|]. split.
    2:{ rewrite Q13; rewrite ?szwrap32_of_mod32 by (clear - Hw; lia); rewrite ?Z.mod_small by (clear - Hw; lia); reflexivity. }
    unfold LVARS; cbn [w_r]. regs_via Hfr.
  Qed.

  (** + 0x1058 .. the loop head (bits < 32) or its exit (bits >= 32): wrap in a3, flags read, both nonzero *)
  Lemma length_A : forall s c r R M,
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> getr R 13 = zw (is_wrap s) -> RINV (cv_NI v) (cv_NO v) r ->
    0 < is_wrap s < 8 -> is_flags s <> 0 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    exists R1,
      if 32 <=? ir_bits r
      then msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom)
           /\ GLE v (is_wrap s) c r R1
      else msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1068))) M s6p_rom)
           /\ GLS v (is_wrap s) c r R1.
  Proof using C.
    intros s c r R M HM HF HV H13 RI Hw Hfn Hflr.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    assert (Hfm : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
    { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros X. apply Hfn.
      destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn].
      - exfalso. rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in X by (clear - Hflr Neg; lia). clear - X Hflr. lia.
      - rewrite Z.mod_small in X by (clear - Hflr Nn; lia); exact X. }
    destruct (Z.leb_spec 32 (ir_bits r)) as [GE|LT].
    - arm_symex_open ilLn 16%nat [false; false; true] [RVal (EVar 46%nat)] [(13, EVar 45%nat)]
        [(45%nat, 8); (46%nat, 2 ^ 32)] v r [is_wrap s; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: try exact Hfz.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "GLA1 LEFT" G end.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (26%bv : reg) as Q27.
      unfold GLE, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      regs_via Hfr; first [exact Q27 | match goal with |- ?G => idtac "GLA1 REG LEFT" G end].
    - arm_symex_open ilLn 16%nat [false; false; false] [RVal (EVar 46%nat)] [(13, EVar 45%nat)]
        [(45%nat, 8); (46%nat, 2 ^ 32)] v r [is_wrap s; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: try exact Hfz.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "GLA2 LEFT" G end.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (14%bv : reg) as Q14.
      unfold GLS, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      regs_via Hfr; first [exact Q14 | match goal with |- ?G => idtac "GLA2 REG LEFT" G end].
  Qed.

  (** NEEDBITS 32 of the gzip trailer from + 0x1058: the entry walk, then the loop (InflNeed6p.need_loop) *)
  Lemma length_need : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> getr R 13 = zw (is_wrap s) ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 < is_wrap s < 8 -> is_flags s <> 0 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    match NEEDBITS 32 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom)
        /\ GLE v (is_wrap s) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 32 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof using C.
    intros s c r R M HM HRC HF HV H13 RI CI Hw Hfn Hflr.
    pose proof RI as RI'. open_rinv RI'.
    assert (WV : 0 <= is_wrap s < 8) by (clear - Hw; lia).
    destruct (length_A s c r R M HM HF HV H13 RI Hw Hfn Hflr) as (R1 & HA).
    destruct (Z.leb_spec 32 (ir_bits r)) as [GE|LT].
    - destruct HA as (Hms1 & GLE1). unfold NEEDBITS. rewrite NEEDBITS_k_done by (cbn; exact GE).
      exists r, R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact GLE1|]. split; [exact RI|]. split; [apply same5_refl | exact GE].
    - destruct HA as (Hms1 & GLS1).
      pose proof (need_loop v 32 (addr! (AddrP.f_inflate + 0x1068)) (addr! (AddrP.f_inflate + 0x10a0))
                    (GLS v (is_wrap s)) (GLE v (is_wrap s)) C ltac:(lia)
                    (length_step_H v C (is_wrap s) WV) (length_step_E v C (is_wrap s) WV) (length_dry v C (is_wrap s) WV)
                    8%nat s c r R1 M HM HRC GLS1 RI CI LT ltac:(cbn; clear - LT Rbits; lia)) as NL.
      change (NEEDBITS_k 8 32) with (NEEDBITS 32) in NL.
      destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
      + destruct NL as (r1 & R2 & E & Hms2 & GLE2 & RI1 & S5 & Hb1 & _). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact GLE2|]. split; [exact RI1|]. split; [exact S5 | clear - Hb1; lia].
      + destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5 & _). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.

  (** + 0x10a8: the trailer's length check (wrap & 4) and DONE (+ 0x1d48), or BAD (+ 0x1428, the dispatch) *)
  Lemma length_B_sim : forall s c r1 R M,
    is_mode s = LENGTH -> 0 < is_wrap s < 8 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> GLE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 32 <= ir_bits r1 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (length_B (mkW s c r1)) R' M' pc'.
  Proof using C.
    intros s c r1 R M Hmode Hw HM HRC HX HJ RI CI Hb32. open_gle HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_total_h _ _ _ _ Msc) as C40.
    assert (Htot32 : 0 <= Z.land (is_total s) 4294967295 < 2 ^ 32) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    unfold length_B. cbn [w_s w_c w_r].
    destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W0|W4]; cbn [negb andb].
    - (* wrap & 4 = 0: no check; DONE *)
      arm_symexP_open j1011_pins (ilSx [] []) 20%nat [true] (@nil (option expr)) [(13, EVar 45%nat)] [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom) R' HR' Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "GLB0 LEFT" G end.
      set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16208)) in *.
      set (r' := irset_ret (irset_bits (irset_hold r1 0) 0) Z_STREAM_END).
      assert (HM1 : LMEM v (mkW (iset_mode s DONE) c r') M1).
      { apply (LMEM_regs v (iset_mode s DONE) c r1 c r'); [| subst r'; reflexivity ..].
        apply (LMEM_store_scalar v C s c r1 _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h M (cv_S v) _ s DONE Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      exists R', M1, pc6p_leave. split; [subst M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split.
      2:{ subst M1 r'. cbn [ir_put irset_ret irset_bits irset_hold]. apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
      split; [exact HM1|]. split.
      { apply (LX_step0 v s c r1 _ c r' HX NH NB); subst r'; try reflexivity; first [live_mode_tac | (cbn; unfold Z_STREAM_END; lia) | exact Xmsg | bk_side]. }
      split; [apply same_blocks_mode|].
      unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret irset_bits irset_hold].
      repeat match goal with |- _ /\ _ => split end;
        first [ assumption
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR' n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
              | match goal with |- ?G => idtac "GLB0 LEAVE LEFT" G end ].
    - assert (Etot : Z.land (is_total s) 4294967295 = is_total s mod 2 ^ 32) by (change 4294967295 with (Z.ones 32); apply Z.land_ones; lia).
      pose proof (cell_lo4g _ _ _ C40) as C40b. rewrite Etot.
      destruct (Z.eqb_spec (ir_hold r1) (is_total s mod 2 ^ 32)) as [EQ|NE]; cbn [negb andb].
      + (* the length matches: DONE *)
        arm_symexP_open j1011_pins (ilSx [] []) 20%nat [false; true] [RVal (EVar 46%nat)] [(13, EVar 45%nat)] [(45%nat, 8); (46%nat, 2 ^ 32)] v r1
          [is_wrap s; is_total s mod 2 ^ 32] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom) R' HR' Hfr Hms.
        5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "GLB1 LEFT" G end.
        set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16208)) in *.
        set (r' := irset_ret (irset_bits (irset_hold r1 0) 0) Z_STREAM_END).
        assert (HM1 : LMEM v (mkW (iset_mode s DONE) c r') M1).
        { apply (LMEM_regs v (iset_mode s DONE) c r1 c r'); [| subst r'; reflexivity ..].
          apply (LMEM_store_scalar v C s c r1 _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
          apply (is6p_upd_mode_h M (cv_S v) _ s DONE Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        exists R', M1, pc6p_leave. split; [subst M1; by_run Hms|].
        cbn [arm_post]. split; [reflexivity|]. split.
        2:{ subst M1 r'. cbn [ir_put irset_ret irset_bits irset_hold]. apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
        split; [exact HM1|]. split.
        { apply (LX_step0 v s c r1 _ c r' HX NH NB); subst r'; try reflexivity; first [live_mode_tac | (cbn; unfold Z_STREAM_END; lia) | exact Xmsg | bk_side]. }
        split; [apply same_blocks_mode|].
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret irset_bits irset_hold].
        repeat match goal with |- _ /\ _ => split end;
          first [ assumption
                | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR' n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
                | match goal with |- ?G => idtac "GLB1 LEAVE LEFT" G end ].
      + (* the length differs: BAD, to the dispatch *)
        arm_symexP_open j1011_pins (ilSx [pc6p_disp] []) 20%nat [false; false] [RVal (EVar 46%nat)] [(13, EVar 45%nat)] [(45%nat, 8); (46%nat, 2 ^ 32)] v r1
          [is_wrap s; is_total s mod 2 ^ 32] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10a0))) M s6p_rom) R' HR' Hfr Hms.
        5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try arm_side.
        all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "GLB2 LEFT" G end.
        set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflate_13)) in *.
        set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
        set (c' := icset_msg c MSG_incorrect_length_check).
        assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_length_check HM Hput)).
        assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
        { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
          apply (is6p_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        pose proof (icset_msg_facts c MSG_incorrect_length_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
        arm_disp C HM2 Hfr R2 Hms2 G8' Hfr2.
        exists R2, M2, (arm6p_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
        cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
        * split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
          -- apply (LX_step0 v s c r1 (iset_mode s BAD) c' r1 HX NH NB); try reflexivity;
               first [exact Xret | (subst c'; rewrite E11; unfold MSG_incorrect_length_check; lia) | live_mode_tac | bk_side].
          -- unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G8'].
             regs_via2 Hfr2 Hfr; first [ assumption
                                       | lazymatch goal with |- getr ?R2 27 = _ =>
                                           match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr (26%bv : reg) eq_refl); assumption end end
                                       | match goal with |- ?G => idtac "GLB2 REG LEFT" G end].
        * subst M2 M1.
          apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
          apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.

  (** + 0x1058 with wrap 1..7 and flags = 0 (zlib, and auto-detect's zlib): + 0x1d40, DONE, the leave *)
  Lemma length_f0_j : forall s c r R M,
    is_mode s = LENGTH -> 0 < is_wrap s < 8 -> is_flags s = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    getr R 13 = zw (is_wrap s) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_leave) M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END))) R' M' pc6p_leave.
  Proof using C.
    intros s c r R M Hmode Hw Hf HM HRC HX HF HV H13 RI CI.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. open_frame Mfr.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw0 : is_wrap s <> 0) by (clear - Hw; lia).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. rewrite Hf in C24.
    arm_symex_open (ilSx [] []) 16%nat [false; true] [RVal (ELit 0)] [(13, EVar 45%nat)] [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) R' HR' Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "GLF0 LEFT" G end.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16208)) in *.
    set (r' := irset_ret r Z_STREAM_END).
    assert (HM1 : LMEM v (mkW (iset_mode s DONE) c r') M1).
    { apply (LMEM_regs v (iset_mode s DONE) c r c r'); [| subst r'; reflexivity ..].
      apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M (cv_S v) _ s DONE Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R', M1. split; [subst M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split.
    2:{ subst M1 r'. cbn [ir_put irset_ret]. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    split; [exact HM1|]. split.
    { apply (LX_step0 v s c r _ c r' HX NH NB); subst r'; try reflexivity; first [live_mode_tac | (cbn; unfold Z_STREAM_END; lia) | exact Xmsg | bk_side]. }
    split; [apply same_blocks_mode|].
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_ret].
    repeat match goal with |- _ /\ _ => split end;
      first [ assumption
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR' n as G; rewrite G; first [reflexivity | assumption | f_equal; lia] end
            | match goal with |- ?G => idtac "GLF0 LEAVE LEFT" G end ].
  Qed.

  (** the gzip trailer from + 0x1058 (gzip wrap, flags <> 0): NEEDBITS 32, then length_B_sim, or the dry leave *)
  Lemma length_gz_j : forall s c r R M,
    is_mode s = LENGTH -> (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) ->
    is_flags s <> 0 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    getr R 13 = zw (is_wrap s) -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1050))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_LENGTH (mkW s c r)) R' M' pc'.
  Proof using C.
    intros s c r R M Hmode Hg Hfn Hflr HM HRC HX HF HV H13 RI CI.
    assert (Hw : 0 < is_wrap s < 8) by (clear - Hg; destruct Hg as [E|[E|[E|E]]]; rewrite E; lia).
    assert (Hw0 : is_wrap s <> 0) by (clear - Hw; lia).
    pose proof (length_need s c r R M HM HRC HF HV H13 RI CI Hw Hfn Hflr) as HN.
    open_lx HX.
    destruct (NEEDBITS 32 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
    - destruct HN as (r1 & R1 & -> & Hms1 & GLE1 & RI1 & S5 & Hb1).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_LENGTH_rungz s c r c r1 Hw0 Hfn EN).
      assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
      assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
      assert (HX1 : LX v (mkW s c r1)).
      { apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
        right; right; right. split; [exact Hg | exact Hflr]. }
      destruct (length_B_sim s c r1 R1 M Hmode Hw HM1 HRC1 HX1 GLE1 RI1 CI Hb1) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
    - destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
      destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
      rewrite (arm_LENGTH_leavegz s c r _ Hw0 Hfn EN).
      exists R1, M, pc6p_leave. split; [exact Hms1|].
      cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
      split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
      split; [| split; [apply same_blocks_refl | exact HL1]].
      apply (LX_step v s c r s c r1 HX); try reflexivity; [exact Xlive | | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
      right; right; right. split; [exact Hg | exact Hflr].
  Qed.

  (** + 0x42c with wrap 1..7 and flags = 0: len_entry, then length_f0_j *)
  Lemma length_f0 : forall s c r R M,
    is_mode s = LENGTH -> 0 < is_wrap s < 8 -> is_flags s = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_leave) M' s6p_rom)
      /\ arm_post v (mkW s c r) M (ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END))) R' M' pc6p_leave.
  Proof using C.
    intros s c r R M Hmode Hw Hf HM HRC HX HF HV RI CI.
    destruct (len_entry s c r R M HM HF HV RI ltac:(clear - Hw; lia)) as (R1 & Hms1 & HF1 & HV1 & H13).
    destruct (length_f0_j s c r R1 M Hmode Hw Hf HM HRC HX HF1 HV1 H13 RI CI) as (R' & M' & Hms2 & HPOST).
    exists R', M'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HPOST].
  Qed.

  (** + 0x42c on the gzip trailer: len_entry, then length_gz_j *)
  Lemma length_gz : forall s c r R M,
    is_mode s = LENGTH -> (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) ->
    is_flags s <> 0 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x42c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_LENGTH (mkW s c r)) R' M' pc'.
  Proof using C.
    intros s c r R M Hmode Hg Hfn Hflr HM HRC HX HF HV RI CI.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hg; destruct Hg as [E|[E|[E|E]]]; rewrite E; lia).
    destruct (len_entry s c r R M HM HF HV RI Hwr) as (R1 & Hms1 & HF1 & HV1 & H13).
    destruct (length_gz_j s c r R1 M Hmode Hg Hfn Hflr HM HRC HX HF1 HV1 H13 RI CI) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HPOST].
  Qed.
End LenArm.
End FXG.
