(*         (P2-E13,           ): the P twin of                 (          /           , E13): HEAD's code with a
   gz_header on P. + 0xc18 .. + 0xc28 loads head and stores head->done = -1 (hdh_pre: `ld a3, 48(s9); beqz;
   li a4, -1; sw a4, 72(a3)`, no UBSan alignment check); + 0xc28 is where        's head = NULL walks rejoin
   (InflHdHd2p / 3p / 4p restart there). The gzip path (+ 0xb40) reads no header: hd_gz_ok_h is        's
   InflGzHd3p.hd_gz_ok without its unused cv_hd v = 0 premise (                   mode 1). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Head3ap InflA_Head3bp.
Import InflA_Head3ap.InflA_Head1. Import InflA_Head3bp.InflA_Head2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp Callee6cp InflGzLibp InflGzExl3p InflGzCrcBp InflA_Head3p InflGzHd1p InflGzHd2p InflGzHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp InflHd0p InflHd1p InflHd2p InflHd5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvC GzHeader InflateHead InflatePHead.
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

Section HdPre.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.

  (** + 0xc18 .. + 0xc28 with a header: head->done := -1 *)
  Lemma hdh_pre : forall s c r1 R M hb g, cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> 0 <= is_wrap s < 8 ->
    LMEM v (mkW s c r1) M -> RINV (cv_NI v) (cv_NO v) r1 -> HJE v (is_wrap s) c r1 R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc20))) (wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1))) s6p_rom)
      /\ HJE v (is_wrap s) c r1 R1.
  Proof using C.
    intros s c r1 R M hb g Hhd HH Hwr HM RI HJ. open_hje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _). unfold mapped in Hhmap.
    arm_symexP_open hje_pins (ilSx [(addr! (AddrP.f_inflate + 0xc20))] []) 8%nat [false] [RVal (EVar 46%nat)]
      (@nil (Z * expr)) [(45%nat, 8); (46%nat, 2 ^ 63)] v r1 [is_wrap s; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xc10))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HDHP LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold HJE, LVR.
    repeat match goal with |- _ /\ _ => split end;
      first [ apply (LFIX_frame v _ _ _ HF Hfr); reflexivity
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | match goal with |- ?G => idtac "HDHP CLOSE LEFT" G end ].
  Qed.

  (** the store keeps LMEM / RETC and leaves the header at done = -1 *)
  Lemma hdh_mem : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s c r) (wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1)))
    /\ RETC v (mkW s c r) (wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1)))
    /\ hrep6 (wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1))) (cv_hd v) hb (gzh_set_done g (-1))
    /\ (forall x : word, ~ hfp6 (cv_hd v) hb g (bv_unsigned x) -> wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1)) x = M x)
    /\ (forall x, M x <> None -> wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1)) x <> None).
  Proof using C.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    assert (Hag : agree_out [(cv_hd v + 72, 4)] M (wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall a, M a <> None -> wbytes M (zw (cv_hd v + 72)) (Z_to_le_bytes 4 (-1)) a <> None)
      by (intros a Ha; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 72, 4)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M _ HM Hput Hfar Hag Hg)|].
    split; [exact (RETC_agree_far v C _ _ M _ HRC Hfar Hag)|].
    split; [apply hrep6_st_done; [exact HR | lia | exact (bufs_off_ctx v hb g HC)]|].
    split; [| exact Hg].
    intros x Hx. apply Hag. intros Hin. apply Hx. cbn in Hin. left. lia.
  Qed.

End HdPre.

Section HdGzH.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (**        's hd_gz_ok, any head (the gzip path reads none) *)
  Lemma hd_gz_ok_h : forall v s c r1 R M, ictx v ->
    is_mode s = HEAD -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 -> ir_hold r1 = 35615 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode (hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof using CRC CRCN ROMok.
    intros v s c r1 R M C Hmode Hw W2 Hh HM HRC HX HJ RI.
    pose proof HX as HX0. open_lx HX0.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hwb : 0 <= is_wbits s < 24) by (clear - Xwbits_rng; lia).
    assert (Hg : is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
    { clear - Hw W2.
      assert (Hc : is_wrap s = 1 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 4 \/ is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia.
      destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E in *;
        first [exfalso; apply W2; reflexivity | left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]. }
    destruct (hd_wb_mem v C s c r1 M RI HM HRC) as (HM0 & HRC0 & HF0).
    destruct (hd_gz_c0 v C s c r1 R M Hw W2 Hh Hwb HM RI HJ) as (R1 & Hms1 & A1 & A2 & A11 & HC1).
    assert (Hret0 : ret_ok (zw (addr! (AddrP.f_inflate + 0xb74)))) by (apply ret_ok_lit; [lia | reflexivity]).
    destruct (gz_crcn_call v C ROM ROMok CRCN (hd_s0 s) c r1 R1 (hd_wbm v M s) _ Hret0 HM0 HRC0 RI A1 A2 A11)
      as (R2 & mem2 & Hms2 & B10 & B2 & Hfr2 & HM2 & HRC2 & HF2).
    pose proof (hjc_keep v r1 R1 R2 HC1 Hfr2) as HC2.
    destruct (hd_gz_c2 v C (hd_s0 s) c r1 R2 mem2 HM2 RI B10 B2 HC2) as (R3 & Hms3 & HCC0 & HC3).
    destruct (gz_check_mem v C (hd_s0 s) c r1 mem2 0 RI HM2 HRC2) as (HMa & HRCa & HFa).
    set (Ma := wbytes mem2 (zw (cv_S v + 40)) (Z_to_le_bytes 8 0)) in *.
    set (Mb := wbytes (wbytes Ma (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 31)) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 139)) in *.
    assert (AGb : agree_out (HOLE v) Ma Mb).
    { unfold Mb. apply (hole_wbytes v C); [| lia | cbn; lia]. apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia]. }
    assert (Gb : forall x, Ma x <> None -> Mb x <> None) by (intros x Hx; unfold Mb; apply wbytes_grows; apply wbytes_grows; exact Hx).
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 31)
      by (unfold Mb; repeat (apply cell_write_other; [| lia | lia | lia | cbn; lia | cbn; lia]); apply cell_write_same; lia).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 139)
      by (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) 31 139 ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by (rewrite Ed; reflexivity).
    assert (Emap : map bv_unsigned d = [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) by (rewrite Ed, bytes2_val; reflexivity).
    rewrite <- Hlen in Hrdn.
    assert (HCC : CCALL v (addr! (AddrP.f_inflate + 0xb94)) 0 (Z.of_nat (length d)) R3) by (rewrite Hlen; exact HCC0).
    assert (Hret2 : ret_ok (zw (addr! (AddrP.f_inflate + 0xb94)))) by (apply ret_ok_lit; [lia | reflexivity]).
    destruct (gz_crc_call v C ROM ROMok CRC (iset_check (hd_s0 s) 0) c r1 R3 Ma Mb d _ 0 ltac:(lia) ltac:(rewrite Hlen; lia) Hret2 HMa HRCa RI AGb Gb Hrdn HCC)
      as (R4 & mem4 & Hms4 & B10' & B2' & Hfr4 & HM4 & HRC4 & HF4 & HA).
    rewrite Emap in B10', HA.
    change (icrc32_upd 0 [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) with (icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) in B10', HA.
    remember (icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) as A eqn:EA.
    pose proof (hjc_keep v r1 R3 R4 HC3 Hfr4) as HC4.
    destruct (hd_gz_post v C (iset_check (hd_s0 s) 0) c r1 R4 mem4 A HM4 RI HA B10' B2' HC4) as (R5 & Hms5 & HF5 & HV5 & H27).
    set (r2 := irset_bits (irset_hold r1 0) 0) in *.
    assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). subst r2. destruct r1; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    destruct (gz_mode_mem v C (iset_check (hd_s0 s) 0) c r1 mem4 FLAGS RI HM4 HRC4) as (HM6 & HRC6 & HF6).
    change (Z_to_le_bytes 4 FLAGS) with (Z_to_le_bytes 4 16181) in HM6, HRC6, HF6.
    destruct (gz_check_mem v C (iset_mode (iset_check (hd_s0 s) 0) FLAGS) c r2 (wbytes mem4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16181)) A RI2 HM6 HRC6)
      as (HM7 & HRC7 & HF7).
    assert (ES : iset_mode (hd_gz s) FLAGS = iset_check (iset_mode (iset_check (hd_s0 s) 0) FLAGS) A).
    { rewrite EA. clear - s. unfold hd_gz, hd_s0. destruct (is_wbits s =? 0); destruct s; reflexivity. }
    rewrite ES.
    set (sF := iset_check (iset_mode (iset_check (hd_s0 s) 0) FLAGS) A) in *.
    set (MF := wbytes (wbytes mem4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16181)) (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    pose proof HF5 as HF5'. unfold LFIX, INF_FRAME in HF5'. destruct HF5' as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G19 & G3 & G4).
    destruct (disp6p v sF c r2 R5 MF C HM7 G25 G31 G29 G24 ltac:(subst sF; cbn [is_mode iset_mode iset_check]; cbv [HEAD MEM FLAGS]; lia))
      as (R6 & Hms6 & G8 & G26' & Hfr6).
    exists R6, MF, (arm6p_pc (is_mode sF)). split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
      eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6]. }
    cbn [arm_post]. split; [reflexivity|]. split; [| split].
    - split; [exact HM7|]. split; [exact HRC7|]. split.
      + subst sF r2. exact (hd_gz_lx v s c r1 A Hmode Hg HX).
      + unfold LREG_arm. split; [| split].
        * unfold LFIX, INF_FRAME. repeat split; rewrite Hfr6 by reflexivity; assumption.
        * unfold LVARS in HV5 |- *. cbn [w_r] in HV5 |- *. destruct HV5 as (V9 & V18 & V1 & V22 & V23 & V26).
          repeat split; first [rewrite Hfr6 by reflexivity; assumption | rewrite G26', H27; reflexivity].
        * intros _. exact G8.
    - subst sF. unfold same_blocks. cbn [w_s]. unfold hd_s0.
      destruct (Z.eqb_spec (is_wbits s) 0) as [W0 | W1]; cbn; [rewrite W0; repeat split; reflexivity | repeat split; reflexivity].
    - cbn [w_r]. subst r2. cbn [ir_put irset_bits irset_hold].
      eapply MFRAME_trans; [exact HF0|]. eapply MFRAME_trans; [exact HF2|]. eapply MFRAME_trans; [exact HFa|].
      eapply MFRAME_trans; [exact HF4|]. eapply MFRAME_trans; [exact HF6 | exact HF7].
  Qed.

End HdGzH.
End FXG.
