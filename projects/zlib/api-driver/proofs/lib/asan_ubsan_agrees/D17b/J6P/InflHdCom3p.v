(*         P2-E13: J6U/InflHdCom3.v ported to the plain image by renames (                  ), then P's COMMENT arm
   (                     + 0x126c / + 0x1350 / + 0x12f0 / + 0x1338, the skip's head store with P's LFIX). *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::=
   idtac (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   ob_* / arm_symexP_open / arm_symex_open, the form of          's Ifw1         ;                  (a)); fb goals by
   ob_fbq (context-free closers first); Section lemmas pinned Proof using (their arity as built in      ). *)
(* E13 remainder (          ): the COMMENT arm with a gz_header (cv_hd v = H <> 0), + 0x18b8. FCOMMENT clear: head->comment
   := Z_NULL (+ 0x18d4), mode := HCRC, HCRC's code (cm_skip_h, then InflHdHcrc.hcrc_core_h); FCOMMENT set and no input:
   E12's cm_dry; else E12's entry, the loop with the buffer stores (InflHdCom2.cmh_loop), E12's exit (crc, leave or
   HCRC) on the state with state->length := the scan's length. F3 (          , 10-31): the chain points carry harm_post's
   CLRS; the FCOMMENT-clear one by InflHd3.chp_clear, the scan's by InflHdOrd (HCRC keeps the comment; the scan keeps a
   present buffer present). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzChkp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd.   (* F3 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma gzh_set_comment_same : forall g, gzh_set_comment g (gzh_comment g) = g.
Proof using. intros []; reflexivity. Qed.
(** InflGzExt4.hc_sr_length's text (that file is EXTRA's) *)
Lemma hc_sr_length_h : forall s, SRNGq s -> 0 <= is_length s < 2 ^ 32.
Proof using. intros s H. do 14 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Section ComArmH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "CMSH REG" GG end ] end
          | match goal with |- ?GG => idtac "CMSH CLOSE LEFT" GG end ].

  (** MFRAME is an MFRAMEH for any header *)
  Lemma MFRAMEH_of_MFRAME : forall hb g p0 p1 M M', MFRAME v p0 p1 M M' -> MFRAMEH v hb g p0 p1 M M'.
  Proof using. intros hb g p0 p1 M M' (A & B & E). split; [exact A|]. split; [exact B|]. intros x N1 N2 N3 N4 _. exact (E x N1 N2 N3 N4). Qed.

  (** FCOMMENT clear, a header: + 0x126c .. head->comment := NULL (+ 0x1280) .. `j + 0x1344` .. mode := HCRC .. + 0x1350 *)
  Lemma cm_skip_h : forall s c r R M hb g,
    Z.land (is_flags s) 4096 = 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348)))
           (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof using C.
    intros s c r R M hb g Hf Hhd HH HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 16 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 4 ltac:(lia))); exact Hf).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex_open ilS 16%nat [false; false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 256); (46%nat, 2 ^ 63)] v r [fb; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "CMSH LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** the skip's two stores: LMEM / RETC at mode HCRC, the header with comment = NULL, MFRAMEH *)
  Lemma cm_skip_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (iset_mode s HCRC) c r)
      (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188))
    /\ RETC v (mkW (iset_mode s HCRC) c r)
      (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188))
    /\ hrep6 (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188))
             (cv_hd v) hb (gzh_set_comment g None)
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M
         (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)).
  Proof using C.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    pose proof C as C0. open_ictx C0.
    pose proof (hctx6_comment_kept v hb g None I HC) as HC'. pose proof HC' as HC1. destruct HC1 as (HF' & _).
    set (M1 := wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)).
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)).
    assert (Hag1 : agree_out [(cv_hd v + 56, 8)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg1 : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 56, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    pose proof (LMEM_agree_far v C _ s c r M M1 HM Hput Hfar Hag1 Hg1) as HM1.
    pose proof (RETC_agree_far v C _ _ M M1 HRC Hfar Hag1) as HRC1.
    assert (HR1 : hrep6 M1 (cv_hd v) hb (gzh_set_comment g None)).
    { subst M1. apply hrep6_null_comment; [exact HR|]. intros a Ha. apply (hctx6_bufsep v hb g HC a).
      destruct Ha as [Ha | Ha]; [left | right; left]; exact Ha. }
    assert (HMF1 : MFRAMEH v hb g (ir_put r) (ir_put r) M M1).
    { subst M1. apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    split.
    { apply (LMEM_store_scalar v C s c r _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ s HCRC (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [subst M2; retc_tower C HRC1|].
    split.
    { assert (Hag2 : agree_out [(cv_S v + 8, 4)] M1 M2).
      { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M1 M2 _ hb _ HR1 Hag2); [intros a Ha; subst M2; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF' x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    subst M2. apply MFRAMEH_wb; [exact HMF1 | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End ComArmH.

Section ArmCOMMENTh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** COMMENT's code from its entry, with a gz_header *)
  Lemma com_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = COMMENT -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_COMMENT (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof using CRC CRCN ROMok.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 4096) 0) as [F0 | F1].
    - (* FCOMMENT clear *)
      rewrite (harm_COMMENT_skip_h s c r g (cv_hd v) Hhd F0).
      destruct (cm_skip_h v C s c r R M hb g F0 Hhd HR HM HF HV RI) as (R1 & Hms1 & HFa1 & HV1).
      destruct (cm_skip_mem_facts v C s c r M hb g HC HR HM HRC Hput) as (HM1 & HRC1 & HR1 & HMF1).
      assert (HX1 : LX v (mkW (iset_mode s HCRC) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (hcrc_core_h ROM ROMok CRCN v (iset_mode s HCRC) c r R1 _ hb (gzh_set_comment g None) C eq_refl Hhd
                  (hctx6_comment_kept v hb g None I HC) HR1 (is_head_m s _ Hh0) Hck HM1 HRC1 HX1 HFa1 HV1 RI CI)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW (iset_mode s HCRC) c r) hb g (gzh_set_comment g None) M (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)));
        [apply same_blocks_mode | exact HMF1 | intros x Hx; exact (hfp6_comment_kept _ hb g None x I Hx) | exact HP2 | exact HC
        | left; reflexivity | left; reflexivity |].
      (* F3: the comment buffer, cleared by the struct store, keeps its bytes *)
      pose proof (hrep6_obufs v M hb g HR) as (_ & _ & Bc0). pose proof HR as (HH0 & _ & HH80 & _).
      pose proof (ic_S _ C) as CSx.
      apply (chp_clear v hb g _ [(cv_hd v + 56, 8); (cv_S v + 8, 4)] M);
        [ exact HC | exact Bc0 | apply obuf_c_hfp | intros x Hx; exact (proj1 (hfp6_clear_c v hb g x HC Hx))
        | agree_wb_t | intros x Hx; apply wbytes_grows, wbytes_grows, Hx
        | intros x Hx; cbn in Hx; lia | intros x Hx; exact (proj2 (hfp6_clear_c v hb g x HC Hx))
        | exact (InflHdOrd.hkp_HCRC (mkW (iset_head (iset_mode s HCRC) (cv_hd v)) c r, gzh_set_comment g None)) ].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FCOMMENT set, no input *)
        rewrite (harm_COMMENT_dry_h s c r g (cv_hd v) F1 H0).
        destruct (cm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia) ltac:(cbn; lia) HR).
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_comment g) (gzh_comm_max g))
          as [[[copy len] len'] buf'] eqn:Esc.
        (* F3: the scan keeps a present buffer present *)
        assert (Kbuf : gzh_comment g <> None -> buf' <> None).
        { intros Hn. pose proof (InflHdOrd.scan_store_some (ic_input c) (ir_next r) (ir_have r) true (is_length s)
                                   (gzh_comment g) (gzh_comm_max g) Hn) as X. rewrite Esc in X. exact X. }
        rewrite (harm_COMMENT_scan_h s c r g (cv_hd v) Hhd copy len len' buf' F1 H1 Esc).
        destruct (cm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        rewrite scan_store_ss in Esc.
        destruct (cmh_loop v C (Z.to_nat (ir_have r)) s c r 0 0 (is_length s) (gzh_comment g) R1 M M hb g copy len len' buf'
                    Hhd HC (obuf_kept_refl _) Hlr ltac:(rewrite iset_length_same; exact HM) HRC
                    ltac:(rewrite gzh_set_comment_same; exact HR) (MFRAMEH_refl v hb g _ M) RI CI ltac:(lia) ltac:(lia) HL1
                    ltac:(rewrite Z.sub_0_r; exact Esc))
          as (R2 & M2 & Hms2 & HL2 & H23 & HM2 & HRC2 & HR2 & HMF2 & K2 & Hlr2 & Hcp & Hln).
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        pose proof (hctx6_comment_kept v hb g buf' K2 HC) as HC2.
        set (s' := iset_length s len') in *.
        set (s1 := cm_s1 s' c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1 s'; unfold cm_s1, same_blocks; destruct (hcrc_on _); (split; [reflexivity | split; reflexivity])).
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R3 M3,
                   msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x12e8))) M2 s6p_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M3 s6p_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M2 M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s') eqn:Hon.
          - exact (cmx_crc v C ROM ROMok CRC s' c r copy len R2 M2 Hon Hc Hln Hwr Hck HM2 HRC2 RI CI HL2 H23).
          - destruct (cmx_nocrc v C s' c r copy len R2 M2 Hon Hc Hln HM2 RI Hwr HL2 H23) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s') by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M2. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM2|]. split; [exact HRC2|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        pose proof (hrep6_mframe v hb _ (ir_put r) (ir_put r) M2 M3 HC2 HR2 ltac:(lia) ltac:(lia) HF3) as HR3.
        assert (HMF3 : MFRAMEH v hb g (ir_put r) (ir_put r) M M3)
          by exact (MFRAMEH_trans v hb g g _ _ _ M M2 M3 HMF2 (MFRAMEH_of_MFRAME v hb g _ _ M2 M3 HF3) (fun x Hx => Hx)).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the comment ends here: HCRC *)
          subst len. cbn [Z.eqb negb].
          destruct (cmx_hcrc v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HFa4 & HV4).
          set (M4 := wbytes M3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)) in *.
          assert (HM4 : LMEM v (mkW (iset_mode s1 HCRC) c r1) M4).
          { apply (LMEM_store_scalar v C s1 c r1 _ M3 8 _ HM3r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_mode_h M3 (cv_S v) _ s1 HCRC (lm_sc _ _ _ HM3r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRC4 : RETC v (mkW (iset_mode s1 HCRC) c r1) M4) by (subst M4; retc_tower C HRC3).
          assert (HX4 : LX v (mkW (iset_mode s1 HCRC) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          assert (HR4 : hrep6 M4 (cv_hd v) hb (gzh_set_comment g buf')).
          { assert (Hag4 : agree_out [(cv_S v + 8, 4)] M3 M4).
            { subst M4. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
              intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
            apply (hrep6_agree _ M3 M4 _ hb _ HR3 Hag4); [intros a Ha; subst M4; apply wbytes_grows, Ha|].
            intros x Hx Hfp. destruct HC2 as (HF2 & _). destruct (HF2 x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
          destruct (hcrc_core_h ROM ROMok CRCN v (iset_mode s1 HCRC) c r1 R4 M4 hb (gzh_set_comment g buf') C eq_refl Hhd HC2 HR4
                      ltac:(apply is_head_m; rewrite Es1d; exact Hh0) Hck3 HM4 HRC4 HX4 HFa4 HV4 RI1 CI)
            as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (harm_post_chain v (mkW s c r) (mkW (iset_mode s1 HCRC) c r1) hb g (gzh_set_comment g buf') M M4);
            [| | | exact HP5 | exact HC | left; reflexivity | left; reflexivity |].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode s1 HCRC)) with (is_self_blk s1).
            change (is_window_blk (iset_mode s1 HCRC)) with (is_window_blk s1). change (is_wbits (iset_mode s1 HCRC)) with (is_wbits s1). exact SB1. }
          { cbn [w_r]. change (ir_put r1) with (ir_put r). subst M4.
            apply MFRAMEH_wb; [exact HMF3 | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
            intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
          { intros x Hx. exact (hfp6_comment_kept _ hb g buf' x K2 Hx). }
          { (* F3: the comment buffer: kept present by HCRC, or absent all along *)
            destruct (gzh_comment g) as [lc|] eqn:Ec.
            - right; right. pose proof (InflHdOrd.hkn_c_HCRC (mkW (iset_head (iset_mode s1 HCRC) (cv_hd v)) c r1, gzh_set_comment g buf'))
                as K. apply K. cbn [snd gzh_comment gzh_set_comment]. apply Kbuf. discriminate.
            - left. cbn [gzh_comment gzh_set_comment]. destruct buf' as [lb|]; [| reflexivity].
              destruct K2 as (l0 & E0 & _). discriminate E0. }
        * (* the comment goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (cmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [harm_post]. rewrite (whd_whd0 (mkW s1 c r1) (cv_hd v) ltac:(cbn [w_s]; rewrite Es1d; exact Hh0)).
          split; [reflexivity|]. split.
          { cbn [loop_post]. split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4]. }
          split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF3|].
          split; [unfold whd; cbn [w_s]; apply ih_head | split; [exact HR3|]].
          (* F3: no buffer cleared *)
          apply CLRS_noclr. split; [intros E; exact E | split; [intros E; exact E |]].
          intros E. cbn [gzh_comment gzh_set_comment] in E. destruct (gzh_comment g) as [lc|] eqn:Ec; [| reflexivity].
          exfalso. exact (Kbuf ltac:(discriminate) E).
  Qed.

  Lemma dispatch_h_COMMENT : forall v s c r g, is_mode s = COMMENT ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_COMMENT (mkW (iset_head s (cv_hd v)) c r, g).
  Proof using.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with COMMENT by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_COMMENT_sim : harm_stmt COMMENT.
  Proof using CRC CRCN ROMok.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_COMMENT by exact Hmode.
    change (arm6p_pc COMMENT) with (addr! (AddrP.f_inflate + 0x1264)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (com_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmCOMMENTh.
End FXG.
