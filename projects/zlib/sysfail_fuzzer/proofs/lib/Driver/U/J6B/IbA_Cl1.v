(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require Import IbCtx6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.


Local Definition hideP (P : Prop) : Prop := P.
Local Ltac hide H := let T := type of H in change (hideP T) in H.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

 
Local Ltac cl_side TAB :=
  rewrite ?idx0_probe by (first [lia | nia]);
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6u_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = clo _ =>
      apply (ctab_read_lo16 s6u_segs _ _ _ _ _ _ TAB); lia
  | |- Z.lxor (if _ <? _ then 1 else 0) (if _ <? _ then 1 else 0) <> 0 =>
      rewrite ?Z.mod_small by lia;
      match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
        destruct (Z.ltb_spec a b), (Z.ltb_spec c d); vm_compute; lia end
  | |- context [Z.lor (code_val ?c * 2 ^ 16) (clo ?c)] => rewrite cent_reasm, ?cent_bits; lia
  | |- _ => rewrite ?Z.mod_small by lia; lia
  end.

 
Definition cl_H : Z := (addr! (AddrUS.f_inflateBack + 0x5f8)).
Definition cl_D : Z := (addr! (AddrUS.f_inflateBack + 0x610)).
Definition cl_C : Z := (addr! (AddrUS.f_inflateBack + 0x6b4)).
Definition clC_C : cfg := CFG [] [] [] [(addr! (AddrUS.f_inflateBack + 0x6b4))] [].

 
Lemma cl_dec_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits lb : Z) (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= lb <= 7 ->
  cell s6u_segs M (FR + 112) 8 (S + 136) -> cell s6u_segs M (S + 136) 4 lb -> cell s6u_segs M (S + 120) 8 (S + 1384) ->
  cells s6u_segs M (S + 1384) 4 4 1444 codes -> (forall i, 0 <= i < 1444 -> 0 <= codes i < 2 ^ 32) ->
  code_bits (codes (BITSv hold lb)) <= bits ->
  exists R', msteps s6u_segs (mkst R (zw cl_H) M s6u_rom) (mkst R' (zw cl_C) M s6u_rom)
    /\ getr R' 12 = zw (codes (BITSv hold lb)) /\ getr R' 27 = zw (codes (BITSv hold lb) / 2 ^ 8)
    /\ getr R' 18 = zw (code_bits (codes (BITSv hold lb))) /\ getr R' 26 = zw bits
    /\ (forall q, reg_in q [11; 12; 13; 18; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits lb codes H2 H26 H8 H24 HFR HFRa HS HS2 HSa Hh Hb Hlb C112 C120 C104 TAB TABr Hcb.
  unfold cl_H, cl_C. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv hold lb) ltac:(lia)) as Ce.
  pose proof (code_val_range (codes (BITSv hold lb))) as Rv. pose proof (clo_range (codes (BITSv hold lb))) as Rl.
  symex s6u_segs clC_C 30%nat [false; false; false; true]
    [RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 1384));
     RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 8); (37%nat, 65536); (38%nat, 65536)]
    NoRegions [FR; S; hold; bits; lb; code_val (codes (BITSv hold lb)); clo (codes (BITSv hold lb))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x5f8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (cl_side TAB).
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-CDH" G end.
  assert (Ec : cent (codes (BITSv hold lb)) = codes (BITSv hold lb)) by (unfold cent; apply Z.mod_small; lia).
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite cent_reasm, cent_bits; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite Z.mod_small by lia; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma cl_dec_pull : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte lb : Z)
                           (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 6 -> 1 <= lb <= 7 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 112) 8 (S + 136) -> cell s6u_segs M (S + 136) 4 lb -> cell s6u_segs M (S + 120) 8 (S + 1384) ->
  cells s6u_segs M (S + 1384) 4 4 1444 codes -> (forall i, 0 <= i < 1444 -> 0 <= codes i < 2 ^ 32) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  bits < code_bits (codes (BITSv hold lb)) -> code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps s6u_segs (mkst R (zw cl_H) M s6u_rom)
                (mkst R' (zw cl_C) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ getr R' 12 = zw (codes (BITSv (hold + byte * 2 ^ bits) lb))
    /\ getr R' 27 = zw (codes (BITSv (hold + byte * 2 ^ bits) lb) / 2 ^ 8)
    /\ getr R' 18 = zw (code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb))) /\ getr R' 26 = zw (bits + 8)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 26; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte lb codes H2 H26 H8 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hlb Hhv Hnx Hby
    DfS DnF C112 C120 C104 TAB TABr Cnx Cby WN Hcb1 Hcb2.
  unfold cl_H, cl_C. symex_pc_lit.
  assert (P6 : 2 ^ bits <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv hold lb) ltac:(lia)) as Ce.
  pose proof (TABr (BITSv (hold + byte * 2 ^ bits) lb) ltac:(lia)) as Ce'.
  pose proof (code_val_range (codes (BITSv hold lb))) as Rv. pose proof (clo_range (codes (BITSv hold lb))) as Rl.
  pose proof (code_val_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rv'.
  pose proof (clo_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rl'.
  hide P6. hide P0. hide Sll. hide Eh. hide Bi7.    
  symex_open s6u_segs clC_C 90%nat [false; false; false; false; true; false; false; true; false; false; true]
    [RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 1384));
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (EVar 43%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, EVar 39%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^6); (35%nat, 7); (36%nat, 8); (37%nat, 65536); (38%nat, 65536);
     (39%nat, 2^31); (40%nat, 2^63); (41%nat, 256); (42%nat, 65536); (43%nat, 65536)]
    NoRegions [FR; S; hold; bits; lb; code_val (codes (BITSv hold lb)); clo (codes (BITSv hold lb)); have; nx; byte;
               code_val (codes (BITSv (hold + byte * 2 ^ bits) lb)); clo (codes (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x5f8))) M s6u_rom) R' HR Hfr Hms. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: unfold hideP in *.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDP" G end.
  set (h' := hold + byte * 2 ^ bits) in *.
  assert (Ec : cent (codes (BITSv h' lb)) = codes (BITSv h' lb)) by (unfold cent; apply Z.mod_small; lia).
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite cent_reasm, cent_bits; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Definition cl_R : Z := (addr! (AddrUS.f_inflateBack + 0x66c)).
Definition clI_C : cfg := CFG [] [] [ELit AddrUS.f_ib_in] [AddrUS.f_ib_in] [].
Definition clF_C : cfg := CFG [] [] [] [(addr! (AddrUS.f_inflateBack + 0x115c))] [].

 
Lemma cl_dec_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP hold bits lb : Z) (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 10 = zw 0 ->
  getr R 22 = zw AddrUS.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= lb <= 7 ->
  cell s6u_segs M (FR + 112) 8 (S + 136) -> cell s6u_segs M (S + 136) 4 lb -> cell s6u_segs M (S + 120) 8 (S + 1384) ->
  cells s6u_segs M (S + 1384) 4 4 1444 codes -> (forall i, 0 <= i < 1444 -> 0 <= codes i < 2 ^ 32) ->
  cell s6u_segs M (FR + 136) 8 CP ->
  bits < code_bits (codes (BITSv hold lb)) ->
  exists R', msteps s6u_segs (mkst R (zw cl_H) M s6u_rom) (mkst R' (zw AddrUS.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw cl_R /\ getr R' 26 = zw bits
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP hold bits lb codes H2 H26 H8 H24 H10 H21 HFR HFRa HS HS2 HSa HCP Hh Hb Hlb C112 C120 C104 TAB TABr
    C136 Hcb.
  unfold cl_H, cl_R. symex_pc_lit.
  pose proof (BITSv_bound hold lb ltac:(lia)) as Bi.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv hold lb) ltac:(lia)) as Ce.
  pose proof (code_val_range (codes (BITSv hold lb))) as Rv. pose proof (clo_range (codes (BITSv hold lb))) as Rl.
  symex s6u_segs clI_C 40%nat [false; false; false; false; false]
    [RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 1384));
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (10, ELit 0); (22, ELit AddrUS.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 8); (37%nat, 65536); (38%nat, 65536);
     (39%nat, 2^63)]
    NoRegions [FR; S; hold; bits; lb; code_val (codes (BITSv hold lb)); clo (codes (BITSv hold lb)); CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x5f8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma cl_dec_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw cl_R) M s6u_rom) (mkst R' (zw (addr! (AddrUS.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold cl_R. symex_pc_lit.
  symex s6u_segs clF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x66c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

 
Lemma cl_dec_ret : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits n nx byte lb : Z)
                          (codes : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 26 = zw bits ->
  getr R 10 = zw n -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 6 -> 1 <= lb <= 7 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 112) 8 (S + 136) -> cell s6u_segs M (S + 136) 4 lb -> cell s6u_segs M (S + 120) 8 (S + 1384) ->
  cells s6u_segs M (S + 1384) 4 4 1444 codes -> (forall i, 0 <= i < 1444 -> 0 <= codes i < 2 ^ 32) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps s6u_segs (mkst R (zw cl_R) M s6u_rom)
                (mkst R' (zw cl_C) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (n - 1)
    /\ getr R' 12 = zw (codes (BITSv (hold + byte * 2 ^ bits) lb))
    /\ getr R' 27 = zw (codes (BITSv (hold + byte * 2 ^ bits) lb) / 2 ^ 8)
    /\ getr R' 18 = zw (code_bits (codes (BITSv (hold + byte * 2 ^ bits) lb))) /\ getr R' 26 = zw (bits + 8)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 26; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits n nx byte lb codes H2 H26 H8 H24 H23 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hlb Hn Hnx Hby
    DfS DnF C112 C120 C104 TAB TABr Cnx Cby WN Hcb2.
  unfold cl_R, cl_C. symex_pc_lit.
  assert (P6 : 2 ^ bits <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv (hold + byte * 2 ^ bits) lb) ltac:(lia)) as Ce'.
  pose proof (code_val_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rv'.
  pose proof (clo_range (codes (BITSv (hold + byte * 2 ^ bits) lb))) as Rl'.
  symex s6u_segs clC_C 60%nat [false; false; false; true; false; false; true]
    [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EVar 39%nat);
     RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (26, EVar 35%nat); (10, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^6); (35%nat, 7); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 8); (40%nat, 65536); (41%nat, 65536)]
    NoRegions [FR; S; hold; bits; n; nx; byte; lb;
               code_val (codes (BITSv (hold + byte * 2 ^ bits) lb)); clo (codes (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x66c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (cl_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDR" G end.
  set (h' := hold + byte * 2 ^ bits) in *.
  assert (Ec : cent (codes (BITSv h' lb)) = codes (BITSv h' lb)) by (unfold cent; apply Z.mod_small; lia).
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite cent_reasm, cent_bits; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
