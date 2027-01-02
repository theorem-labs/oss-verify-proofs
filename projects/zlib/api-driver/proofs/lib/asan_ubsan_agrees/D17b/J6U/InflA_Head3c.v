(*        (E12 follow-up,           ): head_ok's second case (wbits <> 0) and head_ok itself, split off InflA_Head3b
   for the         cold bound. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_Head3a InflA_Head3b.

Module InflA_Head2c.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6 InflA_Head1 InflA_Head2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*      speed republish (         ,            ): text-local, statement-free Ltac, copied word for word from       's
   Lib/L1SymSplitE1.v (=          's symex_open / ob_* of G06 Ifw1 41f24d76, renamed); the engine E1/SymEx2Tac is unchanged. *)
(*          's symex_open (Ifw1 41f24d76 l.204-255), renamed *)
Ltac l1sx_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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

(*          's ob_sc .. ob_sok (Ifw1 41f24d76 l.256-294), renamed *)
Ltac l1sx_ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Ltac l1sx_ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Ltac l1sx_ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(*            the J6U front end (InflArmLib6's arm_symexP over l1sx_open; as       's J6P L1SymSplitArm6p.l1sx_armP) *)
Ltac l1sx_armP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  l1sx_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HeadBodyC.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hje HJ :=
    let X := fresh in pose proof HJ as X; unfold HJE in X;
    destruct X as (HF & G9 & G22 & G14 & G19 & G26 & G12); open_fixa HF.
  Ltac regs_via3 HfrD Hfr3 :=
    repeat match goal with |- _ /\ _ => split end;
    try (rewrite HfrD by reflexivity);
    first [ assumption
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
          | match goal with |- ?G => idtac "REGS3 LEFT" G end ].

  Lemma head_ok1 : forall s c r1 R M, is_wbits s <> 0 ->
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    (((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 -> ~ 15 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 -> (is_wbits s = 0 \/ ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) ->
    let len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 in
    let r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4) in
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1) (irset_bits (irset_hold r2 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M W0 Hmode Hw Hwb Hhd HM HRC HX HJ RI CI Hb16 DV M8 BW BW2 len r2. open_hje HJ.
    rewrite (proj2 (Z.eqb_neq _ _) W0). cbv iota.
    { destruct BW2 as [BW2 | BW2]; [exfalso; exact (W0 BW2)|].
      open_ictx C. open_lmem HM. open_rinv RI. open_frame Mfr. unfold mapped in *.   (*      (         ): RETC / LX / CINV opened after the first run *)
      assert (Hwb24 : 0 <= is_wbits s < 24) by (clear - Hwb; lia).
      change (@id Prop (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)) in Hwb.
      assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
      pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
      pose proof (is6_wbits_h _ _ _ _ Msc) as C56.
      assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw1 : (Z.land (is_wrap s) 1 =? 0) = false) by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity).
      pose proof (mod31_cell M Mrod : cell s6u_segs M (0 + AddrU.a_inflate_10) 8 595056260442243601) as Crod.
      unfold head_B. cbn [w_s w_c w_r].
      assert (Hhx : 0 <= hx (ir_hold r1) < 2 ^ 57).
      { unfold hx. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)) as HX1.
        assert (HX2 : 0 <= ir_hold r1 / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
        first [ (clear - HX1 HX2; lia) | lia ]. }   (*      (         ): lia over its two facts *)
      assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
      assert (Hm4' : 0 <= ir_hold r1 mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
      assert (BW' : ~ 7 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) by (clear - BW; lia).
      (* [comment removed for export] *)
      let T := type of Hw in change (@id Prop T) in Hw. let T := type of CWB in change (@id Prop T) in CWB.   (*      step 2 (         ): run 1 needs neither disjunction *)
      l1sx_armP hje_pins ilS 60%nat [true; false; false; false; false; false; true; true]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 595056260442243601); RVal (EVar 46%nat)]
        [(14, EVar 45%nat)] [(45%nat, 8); (46%nat, 24)] v r1 [is_wrap s; is_wbits s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      (* the run's five assertions, one sentence each, last goal first (l1sx_open) *)
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: l1sx_ob_vb.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: try (lazymatch type of Hw with @id Prop ?T => change T in Hw end). all: try (lazymatch type of CWB with @id Prop ?T => change T in CWB end).
      all: try wrap_brc Hw.
      all: try arm_side.
      all: try match goal with |- ?G => idtac "LEFTA" G end.
      open_retc HRC. open_lx HX. open_cinv CI. try (unfold mapped in *).
      set (k := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4) in *.
      assert (Edm : zaluw ALU_SLL 256 k = 2 ^ len).
      { rewrite zaluw_sll_small; [| lia | clear - Hm4; lia | clear - BW' Hm4; assert (2 ^ k <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia); lia].
        subst len. change 256 with (2 ^ 8). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      rewrite Edm in Hms1.
      set (MA1 := wbytes M (zw (cv_S v + 28)) (Z_to_le_bytes 4 0)) in *.
      set (MA := wbytes MA1 (zw (cv_S v + 32)) (Z_to_le_bytes 4 (2 ^ len))) in *.
      set (sA := iset_dmax (iset_flags s 0) (2 ^ len)).
      assert (HMA1 : LMEM v (mkW (iset_flags s 0) c r1) MA1).
      { apply (LMEM_store_scalar v C s c r1 _ M 28 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_flags_h M (cv_S v) _ s 0 Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HMA : LMEM v (mkW sA c r1) MA).
      { apply (LMEM_store_scalar v C _ c r1 _ MA1 32 _ HMA1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_dmax_h MA1 (cv_S v) _ _ _ (lm_sc _ _ _ HMA1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      (* [comment removed for export] *)
      symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
      assert (A2 : getr R1 2 = zw (cv_sp v - 256)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
      assert (HmapA : mapped MA (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH)) by (subst MA MA1; apply mapped_wbytes; apply mapped_wbytes; exact (lm_map_f _ _ _ HM)).
      destruct (adler_null6 v C R1 MA (addr! (AddrU.f_inflate + 0x2388)) A11 A12 A1 A2 ltac:(lia) ltac:(reflexivity) HmapA) as (R2 & MA' & Hms2 & B10 & Hfr2 & HagA & HgA).
      assert (HMA' : LMEM v (mkW sA c r1) MA') by (exact (LMEM_agree_scratch v C sA c r1 MA MA' HMA Hput HagA HgA)).
      (* [comment removed for export] *)
      pose proof HMA' as HMA''. clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
      clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb.
      open_lmem HMA''. open_frame Mfr. unfold mapped in *.
      assert (B2 : getr R2 2 = zw (cv_sp v - 256)) by (rewrite (Hfr2 (2%bv : reg) eq_refl); exact A2).
      assert (B27 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G27).
      assert (B8 : getr R2 18 = zw (cv_ZP v)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G8).
      assert (B9 : getr R2 9 = zw (cv_P0 v + ir_put r1)) by (rewrite (Hfr2 (9%bv : reg) eq_refl), (Hfr1 (9%bv : reg) eq_refl); exact G9).
      assert (B19 : getr R2 20 = zw (cv_I0 v + ir_next r1)) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact G19).
      assert (B26 : getr R2 27 = zw (ir_have r1)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
      assert (B22 : getr R2 25 = zw (ir_hold r1)) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G22).
      assert (B3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
      assert (B4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
      clear HR1.
      rewrite bit13_exec by exact Rhold64.
      (* [comment removed for export] *)
      set (m := if negb (0 <=? szwrap 64 (ir_hold r1 * 2 ^ 50)) then DICTID else TYPE).
      assert (Hm : (0 <= szwrap 64 (ir_hold r1 * 2 ^ 50) /\ m = TYPE) \/ (szwrap 64 (ir_hold r1 * 2 ^ 50) < 0 /\ m = DICTID)).
      { subst m. destruct (Z.leb_spec 0 (szwrap 64 (ir_hold r1 * 2 ^ 50))); [left | right]; split; try reflexivity; lia. }
      assert (HB : exists R3,
        msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom)
               (mkst R3 (Z_to_bv 64 pc6_disp)
                  (wbytes (wbytes (wbytes MA' (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) s6u_rom)
        /\ getr R3 1 = zw 16209 /\ getr R3 13 = zw (cv_ZP v) /\ getr R3 11 = zw (cv_flush v)
        /\ getr R3 25 = zw 0 /\ getr R3 19 = zw 0 /\ getr R3 26 = zw (cv_I0 v + ir_next r1) /\ getr R3 23 = zw (ir_have r1)
        /\ (forall rg, reg_in rg [10; 25; 19; 26; 23; 11; 13; 1]%bv = false -> getr R3 rg = getr R2 rg)).
      { destruct Hm as [[Hs ->] | [Hs ->]].
        - (*      (         ): a smaller context for the run and its side goals *)
          try clear Hms1. try clear Hms2. try clear HagA. try clear HgA. try clear HM. try clear HRC. try clear HX. try clear HJ. try clear Crod. try clear Hfr1. try clear Hfr2. try clear A11. try clear A12. try clear A1. try clear A2. try clear HMA. try clear HMA1. try clear Edm. try clear DV. try clear M8. try clear BW. try clear BW'. try clear Hb16. try clear Hhd. try clear C48. try clear C56. try clear Hwb24. try clear Hwr. try clear Hw1. try clear Hhx. try clear Hq4. try clear Hm4. try clear Hm4'. try clear Hw. try clear Hwb. try clear BW2. try clear Hmode. try clear W0.
          let T := type of CWB in change (@id Prop T) in CWB.
          arm_symexP (@nil (Z * expr)) ilS 30%nat [true]
            [RVal (EVar 35%nat); RVal (ELit 16209)]
            pinsB (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- ?G => idtac "LEFTB1" G end.
          exists R3. split; [by_run Hms3|].
          symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (13%bv : reg) as Q13. symex_reg HR3 (11%bv : reg) as Q11.
          symex_reg HR3 (25%bv : reg) as Q22. symex_reg HR3 (19%bv : reg) as Q18. symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (23%bv : reg) as Q24.
          repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3.
        - (*      (         ): a smaller context for the run and its side goals *)
          try clear Hms1. try clear Hms2. try clear HagA. try clear HgA. try clear HM. try clear HRC. try clear HX. try clear HJ. try clear Crod. try clear Hfr1. try clear Hfr2. try clear A11. try clear A12. try clear A1. try clear A2. try clear HMA. try clear HMA1. try clear Edm. try clear DV. try clear M8. try clear BW. try clear BW'. try clear Hb16. try clear Hhd. try clear C48. try clear C56. try clear Hwb24. try clear Hwr. try clear Hw1. try clear Hhx. try clear Hq4. try clear Hm4. try clear Hm4'. try clear Hw. try clear Hwb. try clear BW2. try clear Hmode. try clear W0.
          let T := type of CWB in change (@id Prop T) in CWB.
          arm_symexP (@nil (Z * expr)) ilS 30%nat [false]
            [RVal (EVar 35%nat); RVal (ELit 16209)]
            pinsB (@nil (nat * Z)) v r1 (@nil Z) NoVals F0
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2388))) MA' s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- ?G => idtac "LEFTB2" G end.
          exists R3. split; [by_run Hms3|].
          symex_reg HR3 (1%bv : reg) as Q1. symex_reg HR3 (13%bv : reg) as Q13. symex_reg HR3 (11%bv : reg) as Q11.
          symex_reg HR3 (25%bv : reg) as Q22. symex_reg HR3 (19%bv : reg) as Q18. symex_reg HR3 (26%bv : reg) as Q25. symex_reg HR3 (23%bv : reg) as Q24.
          repeat match goal with |- _ /\ _ => split end; try assumption. fr_weak Hfr3. }
      clear Hm. destruct HB as (R3 & Hms3 & Q1 & Q13 & Q11 & Q22 & Q18 & Q25 & Q24 & Hfr3).
      set (MB1 := wbytes MA' (zw (cv_S v + 40)) (Z_to_le_bytes 8 1)) in *.
      set (MB2 := wbytes MB1 (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 1)) in *.
      set (MB := wbytes MB2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)) in *.
      set (r3 := mkIR (ir_next r1) (ir_have r1) (ir_put r1) (ir_left r1) 0 0 (ir_in r1) (ir_out r1) (ir_ret r1)).
      set (c' := icset_adler c 1).
      set (s' := iset_mode (iset_check (iset_flags (iset_dmax s (2 ^ len)) 0) 1) m).
      assert (HMB1 : LMEM v (mkW (iset_check sA 1) c r3) MB1).
      { apply (LMEM_regs v (iset_check sA 1) c r1 c r3); [| reflexivity ..].
        apply (LMEM_store_scalar v C sA c r1 _ MA' 40 _ HMA'); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_check_h MA' (cv_S v) _ sA 1 (lm_sc _ _ _ HMA')); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HMB2 : LMEM v (mkW (iset_check sA 1) c' r3) MB2) by (exact (LMEM_store_adler v C _ c r3 MB1 1 HMB1 Hput)).
      assert (HMB : LMEM v (mkW s' c' r3) MB).
      { replace s' with (iset_mode (iset_check sA 1) m) by (subst s' sA; destruct s; reflexivity).
        apply (LMEM_store_scalar v C _ c' r3 _ MB2 8 _ HMB2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h MB2 (cv_S v) _ _ m (lm_sc _ _ _ HMB2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (Hmv : m = TYPE \/ m = DICTID) by (subst m; destruct (0 <=? _); [left | right]; reflexivity).
      (* [comment removed for export] *)
      assert (Q2 : getr R3 2 = zw (cv_sp v - 256)) by (rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2).
      assert (Q27 : getr R3 8 = zw (cv_S v)) by (rewrite (Hfr3 (8%bv : reg) eq_refl); exact B27).
      assert (Hsm : is_mode s' = m) by (subst s'; destruct s; reflexivity).
      assert (Hrange : HEAD <= is_mode s' <= HEAD + 30) by (rewrite Hsm; clear - Hmv; destruct Hmv as [E|E]; rewrite E; cbv [HEAD TYPE DICTID]; lia).
      destruct (disp6u v s' c' r3 R3 MB C HMB Q2 Q27 Hrange) as (R' & Hms4 & G26' & HfrD).
      pose proof (icset_adler_facts c 1) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      exists R', MB, (arm6_pc (is_mode s')).
      split.
      { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [| exact Hms3].
        eapply msteps_trans; [| exact Hms2]. subst MA MA1. by_run Hms1. }
      replace (irset_bits (irset_hold r2 0) 0) with r3 by (subst r2 r3; reflexivity).
      cbn [arm_post]. split; [reflexivity|]. split; [| split].
      - split; [exact HMB|]. split.
        { subst MB MB2 MB1. apply (RETC_regs v (mkW s c r1)); [| reflexivity].
          do 3 (apply (RETC_other _ C); [| solve [cbn; lia] | solve [cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | solve [retc_disj] ]).
          apply (RETC_agree_scratch v C _ MA MA'); [| exact HagA]. subst MA MA1. retc_tower C HRC. }
        split.
        + unfold LX; cbn [w_s w_c w_r]. subst s' c' r3. rewrite E9. cbn [ir_in ir_ret].
          replace (is_wrap (iset_mode _ m)) with (is_wrap s) by (destruct s; reflexivity).
          replace (is_wbits (iset_mode _ m)) with (is_wbits s) by (destruct s; reflexivity).
          replace (is_flags (iset_mode _ m)) with 0 by (destruct s; reflexivity).
          replace (is_mode (iset_mode _ m)) with m by (destruct s; reflexivity).
          replace (is_havedict (iset_mode _ m)) with (is_havedict s) by (destruct s; reflexivity).
          refine (conj Xwrap (conj (lxwb_to _ _ _ _ Xwbits (fun E => False_ind _ (W0 E))) (conj _ (conj (or_introl eq_refl) (conj Xin (conj Xret (conj Xmsg (conj Xhd (conj _ _)))))))));
            [destruct Hmv as [-> | ->]; live_mode_tac | destruct Hmv as [-> | ->]; bk_side | destruct Hmv as [-> | ->]; fg_side].
        + unfold LREG_arm. split; [| split].
          * unfold LFIX, INF_FRAME. regs_via3 HfrD Hfr3.
          * unfold LVARS; cbn [w_r r3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. regs_via3 HfrD Hfr3.
          * intros _; exact G26'.
      - subst s'. split; [destruct s; reflexivity | split; destruct s; reflexivity].
      - subst MB MB2 MB1 r3. cbn [ir_put].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_trans v (ir_put r1) (ir_put r1) (ir_put r1) M MA MA'); [| exact (MFRAME_of_scratch v (ir_put r1) MA MA' HagA HgA)].
        subst MA MA1.
        do 2 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
        apply MFRAME_refl.
    }
  Qed.

  Lemma head_ok : forall s c r1 R M,
    is_mode s = HEAD -> (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (is_wbits s = 0 \/ 8 <= is_wbits s <= 23) -> cv_hd v = 0 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HJE v (is_wrap s) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 16 <= ir_bits r1 ->
    (((ir_hold r1 * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + ir_hold r1 / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601 ->
    ir_hold r1 mod 2 ^ 4 = 8 -> ~ 15 < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 -> (is_wbits s = 0 \/ ~ is_wbits s < (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) ->
    let len := (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8 in
    let r2 := irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4) in
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1038))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) 1) (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1) (irset_bits (irset_hold r2 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M. destruct (Z.eq_dec (is_wbits s) 0) as [W0|W0];
      [exact (InflA_Head2.head_ok0 v C s c r1 R M W0) | exact (head_ok1 s c r1 R M W0)].
  Qed.

End HeadBodyC.
End FXG.
End InflA_Head2c.
