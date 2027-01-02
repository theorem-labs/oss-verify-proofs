(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbLib6a IbA_Cl1a IbA_Cl1b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require IbIn6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).
Definition r18_H : Z := (addr! (AddrAS.f_inflateBack + 0x1024)).
Definition r18_R : Z := (addr! (AddrAS.f_inflateBack + 0x1038)).
Definition r18_D : Z := (addr! (AddrAS.f_inflateBack + 0x1110)).
Definition r18H_C : cfg := CFG [] [] [] [r18_H] [].
Definition r18D_C : cfg := CFG [] [] [] [r18_D] [].
Definition r18HD_C : cfg := CFG [] [] [] [r18_H; r18_D] [].
Definition r18I_C : cfg := CFG [] [] [] [AddrAS.f_ib_in] [].
Definition r18N_C : cfg := CFG [] [] [] [pcb_innull3] [].
Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (S hb bits i : Z) (codes : Z -> Z).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H11 : getr R 11 = zw (S + 1384 + 4 * i).
  Hypothesis H19 : getr R 24 = zw hb.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hi : 0 <= i < 1444.
  Hypothesis Hhb : 0 <= hb <= 7.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hv : 18 <= code_val (codes i).
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis TAB : cells s6a_segs M (S + 1384) 4 4 1444 codes.
  Variable RNG : footprint.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Local Ltac pre :=
    pose proof (code_val_range (codes i)) as Rv;
    unfold SHB in H24;
    pose proof (shadow_of_range (S + 1384 + 4 * i + 2) ltac:(lia)) as RV; rewrite shadow_of_div in RV; unfold SHB in RV.
  Lemma r18_skip : hb + 7 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_C) M s6a_rom) (mkst R' (zw r18_D) M s6a_rom)
      /\ getr R' 20 = zw (hb + 7)
      /\ (forall q, reg_in q [10; 11; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hge. pre. unfold cl_C, r18_D.
    symexF_open s6a_segs r18D_C 20%nat [false; true; false; true; true] [RVal (ELit 0); RVal (EVar 36%nat)]
      [(25, ELit 2147450880); (11, EVar 32%nat); (24, EVar 33%nat); (18, EVar 34%nat)]
      [(32%nat, 2^48); (33%nat, 8); (34%nat, 64); (36%nat, 65536)]
      NoRegions [S + 1384 + 4 * i; hb; bits; 0; code_val (codes i)] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflateBack + 0xeb8))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: refold.
    all: try (apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); [lia | lia]).
    all: try sh_rd.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SKIP18" T end; fail]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].
  Qed.
  Lemma r18_loop : bits < hb + 7 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_C) M s6a_rom) (mkst R' (zw r18_H) M s6a_rom)
      /\ getr R' 20 = zw (hb + 7) /\ getr R' 22 = zw bits
      /\ (forall q, reg_in q [10; 11; 20; 22]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hlt. pre. unfold cl_C, r18_H.
    symexF_open s6a_segs r18H_C 20%nat [false; true; false; true; false] [RVal (ELit 0); RVal (EVar 36%nat)]
      [(25, ELit 2147450880); (11, EVar 32%nat); (24, EVar 33%nat); (18, EVar 34%nat)]
      [(32%nat, 2^48); (33%nat, 8); (34%nat, 64); (36%nat, 65536)]
      NoRegions [S + 1384 + 4 * i; hb; bits; 0; code_val (codes i)] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflateBack + 0xeb8))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: refold.
    all: try (apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); [lia | lia]).
    all: try sh_rd.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LOOP18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LOOP18" T end; fail]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End Entry.
Lemma r18_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  getr R 9 = zw FA -> getr R 23 = zw (NF + 32) -> getr R 21 = zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  cell s6a_segs M (FA + 432) 8 CP -> cell s6a_segs M (FA + 400) 8 AddrAS.f_ib_in ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw r18_H) M s6a_rom) (mkst R' (zw AddrAS.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw r18_R
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP H9 H23 H21 HFA HNF HC C392 C432 FpF. unfold r18_H, r18_R.
  symexF_open s6a_segs r18I_C 20%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAS.f_ib_in)]
    [(9, EVar 32%nat); (23, EVar 33%nat); (21, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1024))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALL18" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CALL18" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Lemma r18_ret_fail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw r18_R) M s6a_rom) (mkst R' (zw pcb_innull3) M s6a_rom)
    /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold r18_R, pcb_innull3.
  symexF_open s6a_segs r18N_C 10%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1038))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RFAIL18" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF x b P L need : Z).
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H20 : getr R 20 = zw need.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis Hneed : 0 <= need <= 14.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpN : rng RNG (NF + 32) 8.
  Hypothesis FpNs : rng RNG ((NF + 32) / 2 ^ 3 + 2147450880) 1.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
  Local Ltac pre bt :=
    unfold SHB in H24;
    pose proof (shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bt ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bt 13 ltac:(lia) ltac:(lia)) as P13;
    assert (BB : 0 <= b * 2 ^ bt < 2 ^ 21) by nia.
  Lemma r18_more : forall hd bt have,
    getr R 27 = zw hd -> getr R 18 = zw bt -> getr R 22 = zw bt -> getr R 21 = zw have ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < have < 2 ^ 31 -> bt + 8 < need ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r18_H) M s6a_rom)
                  (mkst R' (zw r18_H) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (b * 2 ^ bt + hd) /\ getr R' 18 = zw (bt + 8) /\ getr R' 22 = zw (bt + 8)
      /\ getr R' 21 = zw (have - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros hd bt have H26 H18 H25 Hc Hh Hb0 Hbn Hc2 Hcond. pre bt. unfold r18_H, r18_H.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 40%nat [true; false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (21, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; 0; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1024))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-M180" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-M180" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-M180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 40%nat [true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (21, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; k; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1024))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-M181" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-M181" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-M181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
  Lemma r18_done : forall hd bt have,
    getr R 27 = zw hd -> getr R 18 = zw bt -> getr R 22 = zw bt -> getr R 21 = zw have ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < have < 2 ^ 31 -> need <= bt + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r18_H) M s6a_rom)
                  (mkst R' (zw r18_D) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (b * 2 ^ bt + hd) /\ getr R' 18 = zw (bt + 8) /\ getr R' 22 = zw (bt + 8)
      /\ getr R' 21 = zw (have - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros hd bt have H26 H18 H25 Hc Hh Hb0 Hbn Hc2 Hcond. pre bt. unfold r18_H, r18_D.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 40%nat [true; false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (21, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; 0; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1024))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-D180" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-D180" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-D180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 40%nat [true; true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (21, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; have; x; b; k; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1024))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-D181" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-D181" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-D181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
  Lemma r18_ret_more : forall hd bt n,
    getr R 27 = zw hd -> getr R 18 = zw bt -> getr R 22 = zw bt -> getr R 10 = zw n ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < n < 2 ^ 31 -> bt + 8 < need ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r18_R) M s6a_rom)
                  (mkst R' (zw r18_H) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (b * 2 ^ bt + hd) /\ getr R' 18 = zw (bt + 8) /\ getr R' 22 = zw (bt + 8)
      /\ getr R' 21 = zw (n - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros hd bt n H26 H18 H25 Hc Hh Hb0 Hbn Hc2 Hcond. pre bt. unfold r18_R, r18_H.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 40%nat [true; false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (10, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; n; x; b; 0; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1038))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RM180" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RM180" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-RM180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 40%nat [true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (10, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; n; x; b; k; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1038))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RM181" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RM181" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-RM181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
  Lemma r18_ret_done : forall hd bt n,
    getr R 27 = zw hd -> getr R 18 = zw bt -> getr R 22 = zw bt -> getr R 10 = zw n ->
    0 <= hd < 2 ^ bt -> 0 <= bt -> bt < need -> 0 < n < 2 ^ 31 -> need <= bt + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r18_R) M s6a_rom)
                  (mkst R' (zw r18_D) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (b * 2 ^ bt + hd) /\ getr R' 18 = zw (bt + 8) /\ getr R' 22 = zw (bt + 8)
      /\ getr R' 21 = zw (n - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros hd bt n H26 H18 H25 Hc Hh Hb0 Hbn Hc2 Hcond. pre bt. unfold r18_R, r18_D.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs r18HD_C 40%nat [true; false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (10, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; n; x; b; 0; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1038))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RD180" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RD180" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-RD180" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs r18HD_C 40%nat [true; true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 34%nat);
         (10, EVar 35%nat); (20, EVar 39%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8);
         (39%nat, 15)]
        NoRegions [NF + 32; hd; bt; n; x; b; k; need] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1038))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try (rewrite ?zalu_sll_small by lia).
      all: refold.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RD181" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RD181" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | rewrite ?zalu_sll_small by lia; f_equal; lia
                                                               | match goal with |- ?G => idtac "G26-RD181" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
End Pull.
End FXG.
