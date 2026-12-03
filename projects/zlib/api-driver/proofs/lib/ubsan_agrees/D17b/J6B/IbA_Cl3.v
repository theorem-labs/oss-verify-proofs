(* E24b, IbA_Cl3 (       ): CODELENS's repeat code 17 (         0x74c-0x7c0): NEEDBITS(here.bits + 3) with at most
   one PULL (here.bits <= 7 and bits >= here.bits after the decode), then len = 0, copy = 3 + BITS(3), on to the
   repeat's check at 0x8d8. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Cl1 IbA_Cl2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** a 32-bit code's top halves from its val *)
Lemma val_top16 : forall v, 0 <= v < 2 ^ 32 -> v / 2 ^ 16 = code_val v.
Proof.
  intros v Hv. rewrite code_val_eq. change 65536 with (2 ^ 16). symmetry. apply Z.mod_small.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.
Lemma val_top20 : forall v, 0 <= v < 2 ^ 32 -> v / 2 ^ 20 = code_val v / 16.
Proof.
  intros v Hv. rewrite <- val_top16 by lia. change (2 ^ 20) with (2 ^ 16 * 16). rewrite Z.div_div by lia. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Definition cl_F : Z := (addr! (AddrU.f_inflateBack + 0x8b4)).
Definition cl_E17 : Z := (addr! (AddrU.f_inflateBack + 0x778)).
Definition cl_R17 : Z := (addr! (AddrU.f_inflateBack + 0x740)).
Definition clE17_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x778))] [].
Definition clF_C3 : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x8b4))] [].

(** enough bits: to NEEDBITS's end (s4 = here.bits + 3) *)
Lemma cl17_go : forall (M : word -> option byte) (R : bvmap 5 word) (bits here : Z),
  getr R 25 = zw bits -> getr R 12 = zw here -> getr R 18 = zw (code_bits here) ->
  0 <= bits < 64 -> 0 <= here < 2 ^ 32 -> code_val here = 17 -> code_bits here + 3 <= bits ->
  exists R', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R' (zw cl_E17) M s6u_rom)
    /\ getr R' 21 = zw (code_bits here + 3)
    /\ (forall q, reg_in q [11; 13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R bits here H24 H12 H18 Hb Hhe Hv Hn.
  unfold cl_C, cl_E17. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  pose proof (val_top16 here Hhe) as T16. pose proof (val_top20 here Hhe) as T20. rewrite Hv in T16, T20.
  change (17 / 16) with 1 in T20.
  symex s6u_segs clE17_C 20%nat [true; false; false; true] (@nil (option expr))
    [(25, EVar 32%nat); (12, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 64); (33%nat, 2^32); (34%nat, 256)]
    NoRegions [bits; here; code_bits here] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-17G" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one byte from next, then NEEDBITS's end *)
Lemma cl17_pull : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte here : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 26 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> getr R 12 = zw here -> getr R 18 = zw (code_bits here) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits -> 0 <= here < 2 ^ 32 -> code_val here = 17 -> code_bits here <= 7 ->
  code_bits here <= bits < code_bits here + 3 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom)
                (mkst R' (zw cl_E17) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 26 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1) /\ getr R' 21 = zw (code_bits here + 3)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 21; 26; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte here H2 H8 H24 H23 H10 H9 H12 H18 HFR HFRa Hh Hb Hhe Hv Hhb Hn Hhv Hnx Hby
    DnF Cnx Cby WN.
  unfold cl_C, cl_E17. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  pose proof (val_top16 here Hhe) as T16. pose proof (val_top20 here Hhe) as T20. rewrite Hv in T16, T20.
  change (17 / 16) with 1 in T20.
  assert (P9 : 2 ^ bits <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs clE17_C 40%nat [true; false; false; false; true; false; false; false]
    [RVal (EVar 38%nat); RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (26, EVar 34%nat); (10, EVar 35%nat); (9, ELit 2);
     (12, EVar 36%nat); (18, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 10); (35%nat, 2^31); (36%nat, 2^32); (37%nat, 256); (38%nat, 2^63);
     (39%nat, 256)]
    NoRegions [FR; hold; bits; have; here; code_bits here; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-17P" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Sll, Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = 0: up to in()'s entry (ra = 0x764) *)
Lemma cl17_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits here : Z),
  getr R 2 = zw FR -> getr R 25 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  getr R 12 = zw here -> getr R 18 = zw (code_bits here) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 <= bits -> 0 <= here < 2 ^ 32 -> code_val here = 17 -> code_bits here <= 7 -> bits < code_bits here + 3 ->
  cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw cl_R17
    /\ getr R' 21 = zw (code_bits here + 3)
    /\ (forall q, reg_in q [1; 10; 11; 13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits here H2 H24 H10 H21 H12 H18 HFR HFRa HCP Hb Hhe Hv Hhb Hn C136.
  unfold cl_C, cl_R17. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  pose proof (val_top16 here Hhe) as T16. pose proof (val_top20 here Hhe) as T20. rewrite Hv in T16, T20.
  change (17 / 16) with 1 in T20.
  symex s6u_segs clI_C 30%nat [true; false; false; false; false] [RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (25, EVar 33%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in); (12, EVar 34%nat); (18, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 10); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^63)]
    NoRegions [FR; bits; here; code_bits here; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x6b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-17C" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma cl17_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw cl_R17) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold cl_R17. symex_pc_lit.
  symex s6u_segs clF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x740))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes: the byte, then NEEDBITS's end (s4 = here.bits + 3 and s7 = bits kept across the call) *)
Lemma cl17_ret : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte hb : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 26 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> getr R 21 = zw (hb + 3) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits -> 0 <= hb <= 7 -> hb <= bits < hb + 3 -> 0 < n < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_R17) M s6u_rom)
                (mkst R' (zw cl_E17) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 26 = zw (bits + 8)
    /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 26; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte hb H2 H8 H24 H23 H10 H9 H20 HFR HFRa Hh Hb Hhb Hn Hnv Hnx Hby DnF Cnx Cby WN.
  unfold cl_R17, cl_E17. symex_pc_lit.
  assert (P9 : 2 ^ bits <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs clE17_C 30%nat [false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (26, EVar 34%nat); (10, EVar 35%nat); (9, ELit 2);
     (21, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 10); (35%nat, 2^31); (36%nat, 11); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; hold; bits; n; hb + 3; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x740))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-17R" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Sll, Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** NEEDBITS's end: DROPBITS(here.bits); len = 0, copy = 3 + BITS(3); DROPBITS(3); to the repeat's check *)
Lemma cl17_fin : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits here : Z),
  getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw (code_bits here) -> getr R 27 = zw (here / 2 ^ 8) ->
  0 <= hold < 2 ^ 64 -> 0 <= here < 2 ^ 32 -> code_bits here + 3 <= bits < 64 ->
  exists R', msteps s6u_segs (mkst R (zw cl_E17) M s6u_rom) (mkst R' (zw cl_F) M s6u_rom)
    /\ getr R' 13 = zw 0 /\ getr R' 14 = zw (3 + (hold / 2 ^ code_bits here) mod 2 ^ 3)
    /\ getr R' 8 = zw (hold / 2 ^ code_bits here / 2 ^ 3) /\ getr R' 25 = zw (bits - code_bits here - 3)
    /\ (forall q, reg_in q [8; 11; 13; 14; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits here H8 H24 H18 H25 Hh Hhe Hb.
  unfold cl_E17, cl_F. symex_pc_lit.
  pose proof (code_bits_range here) as Rb.
  assert (Ec : cent here = here) by (unfold cent; apply Z.mod_small; lia).
  assert (Srl : zalu ALU_SRL hold (here / 2 ^ 8) = hold / 2 ^ code_bits here)
    by (rewrite <- Ec at 1; apply srl_cent; lia).
  symex s6u_segs clF_C3 20%nat [false] (@nil (option expr))
    [(8, EVar 32%nat); (25, EVar 33%nat); (18, EVar 34%nat); (27, EShr (EVar 35%nat) 8)]
    [(32%nat, 2^64); (33%nat, 64); (34%nat, 64); (35%nat, 2^32)]
    NoRegions [hold; bits; code_bits here; here] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x778))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-17F" G end.
  match type of HR with ?T => idtac "HR-17F" T end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; rewrite Srl; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite Srl; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
