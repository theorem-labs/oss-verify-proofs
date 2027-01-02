(*         (P2-C,           ): the P twin of                 (      , E12). HEAD's gzip header (wrap & 2, hold = 1f 8b) on
   the dsl plain image, from + 0xb40: s0 := ra (left), wbits := 15 when 0, crc32(0, NULL, 0) (hd_gz_c0,
   InflGzHd1p.gz_crcn_call), check := 0 and the bytes 1f 8b at sp + 116 / 117, crc32(0, sp + 116, 2) (hd_gz_c2,
   InflGzCrcBp.gz_crc_call), back at + 0xb98: INITBITS, mode := FLAGS, check := the result, a1 := flush, a0 := ZP,
   `j + 0x1410`: ra := s0, t6 / t4 reloaded, `j + 0x16c` (hd_gz_post). The crc value stays a variable (A). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Callee6cp InflGzLibp InflGzCrcBp InflA_Head3ap InflGzHd1p.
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

Definition hd_s0 (s : inflate_state) : inflate_state := if is_wbits s =? 0 then iset_wbits s 15 else s.
Definition hd_wbm (v : icv) (M : word -> option byte) (s : inflate_state) : word -> option byte :=
  if is_wbits s =? 0 then wbytes M (zw (cv_S v + 68)) (Z_to_le_bytes 4 15) else M.

Lemma agree_out_wb2 : forall F m m' a bs, agree_out F m m' -> agree_out F (wbytes m a bs) (wbytes m' a bs).
Proof using.
  intros F m m' a bs. revert m m' a. induction bs as [|b bs IH]; intros m m' a H; cbn [wbytes]; [exact H|].
  apply IH. intros x Hx. destruct (bv_eqb x a); [reflexivity | exact (H x Hx)].
Qed.
Lemma grows_wb2 : forall m m' a bs, (forall x, m x <> None -> m' x <> None) ->
  forall x, wbytes m a bs x <> None -> wbytes m' a bs x <> None.
Proof using.
  intros m m' a bs. revert m m' a. induction bs as [|b bs IH]; intros m m' a H; cbn [wbytes]; [exact H|].
  apply IH. intros x Hx. destruct (bv_eqb x a); [discriminate | exact (H x Hx)].
Qed.

(** the scalar store of wbits (ISLayout field 10, + 56, 4 bytes); IS6hp has no wbits store, J6U has it in InflA_Head3b *)
Lemma is6p_upd_wbits_h : forall mem S p s {h : Z} val,
  is6_scalars mem S p (iset_head s h) -> 0 <= S -> S + is6_SIZE <= 2 ^ 64 ->
  is6_scalars (wbytes mem (zw (S + 68)) (Z_to_le_bytes 4 val)) S p (iset_head (iset_wbits s val) h).
Proof using.
  intros mem S p s h val H HS0 HS1. rewrite is6_scalars_isl in *.
  exact (fields_write_field DPImg.psegs mem S _ _ isl_SIZE 10 68 4%nat val H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Section GzHead2.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.

  (** the callee-saved registers HEAD's gzip code needs back from crc32: s0 = left, s10 = s11 = the next pointer *)
  Definition HJC (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 8 = zw (cv_S v) /\ getr R 9 = zw (ir_left r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 22 = zw (cv_S v + 168) /\ getr R 25 = zw A6P_JTAB /\ getr R 20 = zw 16209
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 27 = zw (cv_I0 v + ir_next r) /\ getr R 26 = zw (cv_I0 v + ir_next r).

  Lemma hjc_keep : forall r R R', HJC r R -> (forall q : reg, reg_in q Callee6p.c_clob = false -> getr R' q = getr R q) -> HJC r R'.
  Proof using.
    intros r R R' (Q25 & Q8 & Q3 & Q4 & Q21 & Q24 & Q19 & Q9 & Q18 & Q22 & Q23 & Q26 & Q27) Hfr. unfold HJC.
    rewrite (Hfr (8%bv : reg) eq_refl), (Hfr (9%bv : reg) eq_refl), (Hfr (3%bv : reg) eq_refl), (Hfr (4%bv : reg) eq_refl),
      (Hfr (22%bv : reg) eq_refl), (Hfr (25%bv : reg) eq_refl), (Hfr (20%bv : reg) eq_refl),
      (Hfr (18%bv : reg) eq_refl), (Hfr (19%bv : reg) eq_refl), (Hfr (23%bv : reg) eq_refl), (Hfr (24%bv : reg) eq_refl),
      (Hfr (27%bv : reg) eq_refl), (Hfr (26%bv : reg) eq_refl).
    repeat split; assumption.
  Qed.

  (** `sw a0, 56(s9)` when wbits = 0: wbits := 15 *)
  Lemma hd_wb_mem : forall s c r M, RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M ->
    LMEM v (mkW (hd_s0 s) c r) (hd_wbm v M s) /\ RETC v (mkW (hd_s0 s) c r) (hd_wbm v M s)
    /\ MFRAME v (ir_put r) (ir_put r) M (hd_wbm v M s).
  Proof using C.
    intros s c r M RI HM HRC. unfold hd_s0, hd_wbm.
    destruct (is_wbits s =? 0); [| split; [exact HM | split; [exact HRC | apply MFRAME_refl]]].
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    split.
    { apply (LMEM_store_scalar v C s c r _ M 68 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_wbits_h M (cv_S v) _ s 15 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (RETC_regs v (mkW s c r)); [retc_tower C HRC | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  Ltac reg_close HR Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity ] end
          | match goal with |- ?GG => idtac "HGZ CLOSE LEFT" GG end ].

  (** + 0xb40 .. `jal crc32` with a0 = a1 = a2 = 0, s0 = left *)
  Lemma hd_gz_c0 : forall s c r1 R M, 0 < is_wrap s < 8 -> Z.land (is_wrap s) 2 <> 0 -> ir_hold r1 = 35615 ->
    0 <= is_wbits s < 24 ->
    LMEM v (mkW s c r1) M -> RINV (cv_NI v) (cv_NO v) r1 -> HJE v (is_wrap s) c r1 R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (hd_wbm v M s) s6p_rom)
      /\ getr R1 1 = zw (addr! (AddrP.f_inflate + 0xb74)) /\ getr R1 2 = zw (cv_sp v - 224) /\ getr R1 11 = zw 0 /\ HJC r1 R1.
  Proof using C.
    intros s c r1 R M Hw W2 Hh Hwb HM RI HJ. open_hje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6p_wbits_h _ _ _ _ Msc) as C56.
    unfold hd_wbm. destruct (Z.eqb_spec (is_wbits s) 0) as [WB0 | WB1].
    - arm_symexP_open hd_pins (ilSx [AddrP.f_crc32] []) 16%nat [false; false; false] [RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZ0a LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJC, INF_FRAME. reg_close HR1 Hfr.
    - arm_symexP_open hd_pins (ilSx [AddrP.f_crc32] []) 16%nat [false; false; true] [RVal (EVar 46%nat)]
        (@nil (Z * expr)) [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb3c))) M s6p_rom) R1 HR1 Hfr Hms.
      5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZ0b LEFT" G end.
      exists R1. split; [by_run Hms|]. unfold HJC, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** + 0xb78 .. `jal crc32` with check := 0 and the bytes 1f 8b at sp + 116 / 117 *)
  Lemma hd_gz_c2 : forall s c r1 R2 mem2, LMEM v (mkW s c r1) mem2 -> RINV (cv_NI v) (cv_NO v) r1 ->
    getr R2 10 = zw 0 -> getr R2 2 = zw (cv_sp v - 224) -> HJC r1 R2 ->
    exists R3,
      msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb74))) mem2 s6p_rom)
        (mkst R3 (Z_to_bv 64 AddrP.f_crc32)
           (wbytes (wbytes (wbytes mem2 (zw (cv_S v + 40)) (Z_to_le_bytes 8 0)) (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 31))
              (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 139)) s6p_rom)
      /\ CCALL v (addr! (AddrP.f_inflate + 0xb94)) 0 2 R3 /\ HJC r1 R3.
  Proof using C.
    intros s c r1 R2 mem2 HM2 RI B10 B2 HC.
    pose proof HC as HC0. destruct HC0 as (P25 & P8 & P3 & P4 & P21 & P24 & P19 & P9 & P18 & P22 & P23 & P26 & P27).
    open_ictx C. pose proof HM2 as HM2'. open_lmem HM2'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0)]
      (ilSx [AddrP.f_crc32] []) 16%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb74))) mem2 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZ2 LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold CCALL, HJC. reg_close HR3 Hfr3.
  Qed.

  (** back at + 0xb98: INITBITS, mode := FLAGS, check := the result, a1 := flush, a0 := ZP, `j + 0x1410`: ra := s0,
      t6 := 88(sp), t4 := 30, `j + 0x16c` *)
  Lemma hd_gz_post : forall s c r1 R4 mem4 A, LMEM v (mkW s c r1) mem4 -> RINV (cv_NI v) (cv_NO v) r1 -> 0 <= A < 2 ^ 32 ->
    getr R4 10 = zw A -> getr R4 2 = zw (cv_sp v - 224) -> HJC r1 R4 ->
    exists R5,
      msteps DPImg.psegs (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb94))) mem4 s6p_rom)
        (mkst R5 (Z_to_bv 64 pc6p_disp) (wbytes (wbytes mem4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16181)) (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) s6p_rom)
      /\ LFIX v R5 /\ LVARS v (mkW s c (irset_bits (irset_hold r1 0) 0)) R5 /\ getr R5 26 = zw (cv_I0 v + ir_next r1).
  Proof using C.
    intros s c r1 R4 mem4 A HM4 RI HA B10 B2 HC.
    destruct HC as (P25 & P8 & P3 & P4 & P21 & P24 & P19 & P9 & P18 & P22 & P23 & P26 & P27).
    open_ictx C. pose proof HM4 as HM4'. open_lmem HM4'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 39%nat); (10, EVar 45%nat); (22, EAdd (EVar 33%nat) (ELit 168));
                (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      (* zlib 1.4 (                 ): the reads come in another order: `ld a0,96(sp)` at + 0xba8 (before the jump),
         then `ld a1,104(sp)` and `ld t6,88(sp)` at + 0x1404 / + 0x140c *)
      (ilSx [pc6p_disp] []) 20%nat (@nil bool) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32)] v r1 [A] NoVals (famA c s)
      (mkst R4 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xb94))) mem4 s6p_rom) R5 HR5 Hfr5 Hms5.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "HGZP LEFT" G end.
    exists R5. split; [by_run Hms5|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r ir_have ir_put ir_hold ir_bits ir_next ir_left irset_bits irset_hold].
    reg_close HR5 Hfr5.
  Qed.
End GzHead2.
End FXG.
