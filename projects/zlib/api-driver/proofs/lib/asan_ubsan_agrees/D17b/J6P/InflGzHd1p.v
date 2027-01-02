(*         (P2-C,           ): the P twin of                 (      , E12). HEAD under a gzip-capable wrap (2 / 3 / 6 / 7)
   on the dsl plain image, part 1: the model (J6U's text: arm_HEAD on the gzip header 1f 8b, and on an even wrap without
   it), the crc32(0, NULL, 0) call generic over its return address (gz_crcn_call), + 0xb40 .. + 0xc18 past the gzip test
   (hd_to_c18), and the even wrap's BAD from + 0xc18 (hd_bad0_ok: + 0xc60 "incorrect header check", + 0x1428 strm->msg /
   mode := BAD, `j + 0x16c`). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp InflA_Head3ap.
Import InflA_Head3ap.InflA_Head1.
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

(** the state after HEAD's gzip header: wbits := 15 when 0, check := crc32(0, 1f 8b) *)
Definition hd_gz (s : inflate_state) : inflate_state :=
  iset_check (iset_check (if is_wbits s =? 0 then iset_wbits s 15 else s) icrc32_init)
    (icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]).

Lemma arm_HEAD_gz : forall s c r r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> ir_hold r1 = 35615 ->
  arm_HEAD ivar_16 (mkW s c r) = ARun tt (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0)).
Proof using.
  intros s c r r1 Hw W2 HN Hh. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq. rewrite Hh.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (35615 =? 35615)) with true by (rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  unfold hd_gz. destruct (is_wbits s =? 0).
  - mstep1 us_eq. mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.

Lemma arm_HEAD_bad0 : forall s c r r1, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 = 0 ->
  (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_HEAD ivar_16 (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1).
Proof using.
  intros s c r r1 Hw W1 Hng HN. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
    by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
  mstep1 BITS_eq. rewrite W1. cbn [Z.eqb orb]. rewrite go_bad_eq. reflexivity.
Qed.

(* HJE's registers (P: LFIX, LVR, a2 = the wrap word, s10 = s11 = the next pointer); var 45 = wrap *)
Definition hd_pins : list (Z * expr) := arm_pins ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 45%nat)].

Section GzHead1.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.

  (** crc32(0, NULL, 0): a0 := 0, the callee-saved registers and everything outside the scratch kept *)
  Lemma gz_crcn_call : forall s c r R1 M ret, ret_ok (zw ret) ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    getr R1 1 = zw ret -> getr R1 2 = zw (cv_sp v - 224) -> getr R1 11 = zw 0 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) M s6p_rom) (mkst R2 (Z_to_bv 64 ret) mem3 s6p_rom)
      /\ getr R2 10 = zw 0 /\ getr R2 2 = zw (cv_sp v - 224)
      /\ (forall q : reg, reg_in q Callee6p.c_clob = false -> getr R2 q = getr R1 q)
      /\ LMEM v (mkW s c r) mem3 /\ RETC v (mkW s c r) mem3 /\ MFRAME v (ir_put r) (ir_put r) M mem3.
  Proof using C CRCN ROMok.
    intros s c r R1 M ret Hret HM HRC RI A1 A2 A11.
    open_ictx C. pose proof HM as HM0. open_lmem HM0. pose proof RI as RI0. open_rinv RI0. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (CRCN M R1 (cv_sp v - 224) (zw ret)) as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { unfold CRC_FR6pJ; clear - Csp; lia. }
    { clear - Csp; lia. }
    { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
    { apply ROMok. exact Mrod. }
    { exact Hret. }
    { exact A1. }
    { exact A2. }
    { exact A11. }
    change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|]. split; [exact Hfr2|].
    split; [exact (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG')|].
    split; [lia|]. split; [exact Hgrow|].
    intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity.
  Qed.

  (** + 0xb40 .. + 0xc18 when there is no gzip header (wrap & 2 = 0, or hold is not 1f 8b) *)
  Lemma hd_to_c18 : forall s c r1 R M, 0 < is_wrap s < 8 -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    LMEM v (mkW s c r1) M -> RINV (cv_NI v) (cv_NO v) r1 -> HJE v (is_wrap s) c r1 R ->
    exists R1, msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom)
               /\ HJE v (is_wrap s) c r1 R1.
  Proof using C.
    intros s c r1 R M Hw Hng HM RI HJ. open_hje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W0 | W1].
    - arm_symexP_open hd_pins (ilSx [(addr! (AddrP.f_inflate + 0xc10))] []) 6%nat [true] (@nil (option expr))
        (@nil (Z * expr)) [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HC18a LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJE, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end.
    - assert (Hh : ir_hold r1 <> 35615) by (destruct Hng as [E|E]; [contradiction | exact E]).
      arm_symexP_open hd_pins (ilSx [(addr! (AddrP.f_inflate + 0xc10))] []) 8%nat [false; true] (@nil (option expr))
        (@nil (Z * expr)) [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HC18b LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJE, LVR. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      repeat match goal with |- _ /\ _ => split end; lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end.
  Qed.

  (** an even wrap (2 / 6) without a gzip header: + 0xc18 .. + 0xc60 .. + 0x1428: "incorrect header check", mode := BAD,
      `j + 0x16c` *)
  Lemma hd_bad0_ok : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 2 \/ is_wrap s = 6) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)) R' M' pc'.
  Proof using C.
    intros s c r1 R M Hmode Hw Hhd HM HRC HX HJ RI. open_hje HJ.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia).
    assert (Hw1 : Z.land (is_wrap s) 1 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    assert (Hw1' : is_wrap s mod 2 = 0) by (clear - Hw; destruct Hw as [-> | ->]; reflexivity).
    arm_symexP_open hd_pins (ilSx [pc6p_disp] []) 30%nat [true; true] [RVal (ELit 0)]
      (@nil (Z * expr)) [(45%nat, 8)] v r1 [is_wrap s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) R' HR' Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HBAD0 LEFT" G end.
    set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrP.a_inflate_11)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
    set (c' := icset_msg c MSG_incorrect_header_check).
    assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_incorrect_header_check HM Hput)).
    assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
    { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_incorrect_header_check) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    arm_disp C HM2 Hfr R2 Hms2 G8' Hfr2.
    exists R2, M2, (arm6p_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
      * unfold LX; cbn [w_s w_c w_r]. subst c'. rewrite E11. replace (is_wrap (iset_mode s BAD)) with (is_wrap s) by (destruct s; reflexivity).
        replace (is_wbits (iset_mode s BAD)) with (is_wbits s) by (destruct s; reflexivity). replace (is_flags (iset_mode s BAD)) with (is_flags s) by (destruct s; reflexivity).
        replace (is_mode (iset_mode s BAD)) with BAD by (destruct s; reflexivity).
        replace (is_havedict (iset_mode s BAD)) with (is_havedict s) by (destruct s; reflexivity).
        refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun _ => or_intror eq_refl)) (conj _ (conj _ (conj Xin (conj Xret (conj _ (conj Xhd (conj _ _))))))))); [live_mode_tac | | unfold MSG_incorrect_header_check; lia | bk_side | fg_side].
        destruct Xflags as [X0 | [(X1 & _ & XO) | [(_ & Xr0) | Xg4]]]; [left; exact X0 | right; left | exfalso; destruct Hw as [E|E]; rewrite E in Xr0; discriminate Xr0
        | right; right; right; exact Xg4].
        split; [exact X1|]. split; [right; reflexivity | exact XO].
      * unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G8'].
        regs_via2 Hfr2 Hfr; first [ assumption
                                  | lazymatch goal with |- getr ?R2 27 = _ =>
                                      match goal with H : getr R2 27 = getr _ 26 |- _ => rewrite H, (Hfr (26%bv : reg) eq_refl); assumption end end
                                  | match goal with |- ?G => idtac "HBAD0 REG LEFT" G end].
    + subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.
End GzHead1.
End FXG.
