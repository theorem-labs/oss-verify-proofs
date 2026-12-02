(* E24b, IbA_Cl2 (       ): CODELENS after the decode (         0x6d8): a length below 16 is stored at lens[have++]
   (0x6d8-0x734, back to the loop's head or to its end at 0x608). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Tab7 IbA_Cl1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** a code's bits from its low half *)
Lemma lo16_bits : forall v, 0 <= v -> (v mod 2 ^ 16) / 2 ^ 8 = code_bits v.
Proof.
  intros v Hv. rewrite code_bits_eq. change 256 with (2 ^ 8).
  apply Z.bits_inj'. intros n Hn. rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec n 8) as [L|G].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia.
    reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** a 32-bit code's val is below 16 exactly when its top 12 bits are 0 *)
Lemma val16_top : forall v, 0 <= v < 2 ^ 32 -> code_val v < 16 -> v / 2 ^ 20 = 0.
Proof.
  intros v Hv H. rewrite code_val_eq in H.
  rewrite Z.mod_small in H by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  change (2 ^ 20) with (65536 * 16). rewrite <- Z.div_div by lia. apply Z.div_small.
  split; [apply Z.div_pos; lia | lia].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Definition cl_X : Z := (addr! (AddrU.f_inflateBack + 0x5e4)).
Definition clHX_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x5f8)); (addr! (AddrU.f_inflateBack + 0x5e4))] [].

(** a length below 16: have + 1 to state + 140, lens[have] = val, DROPBITS(here.bits); the loop's head or its end *)
Lemma cl_lit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits h nl nd here : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits ->
  getr R 12 = zw here -> getr R 27 = zw (here / 2 ^ 8) -> getr R 18 = zw (code_bits here) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> code_bits here <= bits < 64 -> 0 <= here < 2 ^ 32 -> code_val here < 16 ->
  0 <= h < 320 -> 0 <= nl <= 286 -> 0 <= nd <= 30 -> h < nl + nd ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (S + 156) 4 h -> cell s6u_segs M (S + 148) 4 nl -> cell s6u_segs M (S + 152) 4 nd ->
  cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  exists R' pc', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom)
      (mkst R' (zw pc') (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                               (zw (S + h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 (here / 2 ^ 16))) s6u_rom)
    /\ pc' = (if h + 1 <? nl + nd then cl_H else cl_X)
    /\ getr R' 8 = zw (hold / 2 ^ code_bits here) /\ getr R' 25 = zw (bits - code_bits here) /\ getr R' 12 = zw nl
    /\ (forall q, reg_in q [8; 11; 12; 13; 14; 15; 16; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits h nl nd here H2 H26 H8 H24 H12 H25 H18 HFR HFRa HS HS2 HSa Hh Hb Hhe Hv Hhv Hnl Hnd Hlt
    DfS OS Rod C140 C132 C136 C120 C128 W140 WL.
  unfold cl_C. symex_pc_lit.
  pose proof (code_bits_range here) as Rb. pose proof (code_val_range here) as Rv.
  pose proof (val16_top here Hhe Hv) as Hv20.
  assert (Ec : cent here = here) by (unfold cent; apply Z.mod_small; lia).
  assert (Srl : zalu ALU_SRL hold (here / 2 ^ 8) = hold / 2 ^ code_bits here)
    by (rewrite <- Ec at 1; apply srl_cent; lia).
  pose proof (lo16_bits here ltac:(lia)) as Lb.
  destruct (Z.ltb_spec (h + 1) (nl + nd)) as [Hc|Hc].
  - symex s6u_segs clHX_C 40%nat [false; false; false; false; true]
      [RVal (EVar 37%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (12, EVar 36%nat);
       (27, EShr (EVar 36%nat) 8); (18, EVar 40%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^32); (37%nat, 320); (38%nat, 2^31);
       (39%nat, 2^31); (40%nat, 64)]
      NoRegions [FR; S; hold; bits; here; h; nl; nd; code_bits here] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT1" G end.
    exists R', (addr! (AddrU.f_inflateBack + 0x5f8)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_H; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Srl; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite Lb; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs clHX_C 40%nat [false; false; false; false; false]
      [RVal (EVar 37%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (25, EVar 35%nat); (12, EVar 36%nat);
       (27, EShr (EVar 36%nat) 8); (18, EVar 40%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^32); (37%nat, 320); (38%nat, 2^31);
       (39%nat, 2^31); (40%nat, 64)]
      NoRegions [FR; S; hold; bits; here; h; nl; nd; code_bits here] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT2" G end.
    exists R', (addr! (AddrU.f_inflateBack + 0x5e4)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_X; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Srl; reflexivity|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite Lb; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
