(* E24b, IbA_Cl5 (       ): CODELENS's repeat code 18 (         0x864-0x8d4; every val >= 16 other than 16 and 17):
   NEEDBITS(here.bits + 7) with at most one PULL, then len = 0, copy = 11 + BITS(7), on to the repeat's check at
   0x8d8. The go / pull / call / ret_fail / ret lemmas are IbA_Cl3's 17 family rewritten by                  ; the end
   (cl18_fin) by hand. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Cl1 IbA_Cl2 IbA_Cl3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Definition cl_E18 : Z := (addr! (AddrU.f_inflateBack + 0x890)).
Definition cl_R18 : Z := (addr! (AddrU.f_inflateBack + 0x858)).
Definition clE18_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x890))] [].

(** enough bits: to NEEDBITS's end (s4 = here.bits + 7) *)
Lemma cl18_go : forall (M : word -> option byte) (R : bvmap 5 word) (bits here : Z),
  getr R 25 = zw bits -> getr R 12 = zw here -> getr R 18 = zw (code_bits here) ->
  0 <= bits < 64 -> 0 <= here < 2 ^ 32 -> 18 <= code_val here -> code_bits here + 7 <= bits ->
  exists R', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R' (zw cl_E18) M s6u_rom)
    /\ getr R' 21 = zw (code_bits here + 7)
    /\ (forall q, reg_in q [11; 13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R bits here H24 H12 H18 Hb Hhe Hv Hn.
  unfold cl_C, cl_E18. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  pose proof (val_top16 here Hhe) as T16. pose proof (val_top20 here Hhe) as T20.
  assert (T20' : 1 <= code_val here / 16) by (apply Z.div_le_lower_bound; lia).
  symex s6u_segs clE18_C 20%nat [true; false; true; true] (@nil (option expr))
    [(25, EVar 32%nat); (12, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 64); (33%nat, 2^32); (34%nat, 256)]
    NoRegions [bits; here; code_bits here] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-18G" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one byte from next, then NEEDBITS's end *)
Lemma cl18_pull : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte here : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 26 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> getr R 12 = zw here -> getr R 18 = zw (code_bits here) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits -> 0 <= here < 2 ^ 32 -> 18 <= code_val here -> code_bits here <= 7 ->
  code_bits here <= bits < code_bits here + 7 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom)
                (mkst R' (zw cl_E18) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 26 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1) /\ getr R' 21 = zw (code_bits here + 7)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 21; 26; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte here H2 H8 H24 H23 H10 H9 H12 H18 HFR HFRa Hh Hb Hhe Hv Hhb Hn Hhv Hnx Hby
    DnF Cnx Cby WN.
  unfold cl_C, cl_E18. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  pose proof (val_top16 here Hhe) as T16. pose proof (val_top20 here Hhe) as T20.
  assert (T20' : 1 <= code_val here / 16) by (apply Z.div_le_lower_bound; lia).
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs clE18_C 40%nat [true; false; true; false; true; false; false; false]
    [RVal (EVar 38%nat); RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (26, EVar 34%nat); (10, EVar 35%nat); (9, ELit 2);
     (12, EVar 36%nat); (18, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^32); (37%nat, 256); (38%nat, 2^63);
     (39%nat, 256)]
    NoRegions [FR; hold; bits; have; here; code_bits here; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-18P" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Sll, Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = 0: up to in()'s entry (ra = 0x87c) *)
Lemma cl18_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits here : Z),
  getr R 2 = zw FR -> getr R 25 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  getr R 12 = zw here -> getr R 18 = zw (code_bits here) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 <= bits -> 0 <= here < 2 ^ 32 -> 18 <= code_val here -> code_bits here <= 7 -> bits < code_bits here + 7 ->
  cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw cl_R18
    /\ getr R' 21 = zw (code_bits here + 7)
    /\ (forall q, reg_in q [1; 10; 11; 13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits here H2 H24 H10 H21 H12 H18 HFR HFRa HCP Hb Hhe Hv Hhb Hn C136.
  unfold cl_C, cl_R18. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  pose proof (val_top16 here Hhe) as T16. pose proof (val_top20 here Hhe) as T20.
  assert (T20' : 1 <= code_val here / 16) by (apply Z.div_le_lower_bound; lia).
  symex s6u_segs clI_C 30%nat [true; false; true; false; false] [RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (25, EVar 33%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in); (12, EVar 34%nat); (18, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 14); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^63)]
    NoRegions [FR; bits; here; code_bits here; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-18C" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma cl18_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw cl_R18) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold cl_R18. symex_pc_lit.
  symex s6u_segs clF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x858))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes: the byte, then NEEDBITS's end (s4 = here.bits + 7 and s7 = bits kept across the call) *)
Lemma cl18_ret : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte hb : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 26 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> getr R 21 = zw (hb + 7) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits -> 0 <= hb <= 7 -> hb <= bits < hb + 7 -> 0 < n < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_R18) M s6u_rom)
                (mkst R' (zw cl_E18) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 26 = zw (bits + 8)
    /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 26; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte hb H2 H8 H24 H23 H10 H9 H20 HFR HFRa Hh Hb Hhb Hn Hnv Hnx Hby DnF Cnx Cby WN.
  unfold cl_R18, cl_E18. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs clE18_C 30%nat [false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (26, EVar 34%nat); (10, EVar 35%nat); (9, ELit 2);
     (21, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 15); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; hold; bits; n; hb + 7; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x858))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-18R" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Sll, Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** NEEDBITS's end: DROPBITS(here.bits); len = 0, copy = 11 + BITS(7); DROPBITS(7); to the repeat's check *)
Lemma cl18_fin : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits here : Z),
  getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw (code_bits here) -> getr R 27 = zw (here / 2 ^ 8) ->
  0 <= hold < 2 ^ 64 -> 0 <= here < 2 ^ 32 -> code_bits here + 7 <= bits < 64 ->
  exists R', msteps s6u_segs (mkst R (zw cl_E18) M s6u_rom) (mkst R' (zw cl_F) M s6u_rom)
    /\ getr R' 13 = zw 0 /\ getr R' 14 = zw (11 + (hold / 2 ^ code_bits here) mod 2 ^ 7)
    /\ getr R' 8 = zw (hold / 2 ^ code_bits here / 2 ^ 7) /\ getr R' 25 = zw (bits - code_bits here - 7)
    /\ (forall q, reg_in q [8; 11; 13; 14; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits here H8 H24 H18 H25 Hh Hhe Hb.
  unfold cl_E18, cl_F. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  assert (Ec : cent here = here) by (unfold cent; apply Z.mod_small; lia).
  assert (Srl : zalu ALU_SRL hold (here / 2 ^ 8) = hold / 2 ^ code_bits here)
    by (rewrite <- Ec at 1; apply srl_cent; lia).
  symex s6u_segs clF_C3 20%nat [false] (@nil (option expr))
    [(8, EVar 32%nat); (25, EVar 33%nat); (18, EVar 34%nat); (27, EShr (EVar 35%nat) 8)]
    [(32%nat, 2^64); (33%nat, 64); (34%nat, 64); (35%nat, 2^32)]
    NoRegions [hold; bits; code_bits here; here] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x890))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-18F" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; rewrite Srl; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Srl; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
