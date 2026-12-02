(* E24b, IbA_Stored (       ): inflateBack's STORED arm (          0x398; NEEDBITS(32) loop 0x3b0-0x3f4 with PULL;
   the length check at 0x3f8; the copy loop at 0x41c; the end at 0x5d0). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbCb6 IbPull6.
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

(* UBSan's pointer checks after memcpy: (p != 0) ^ (p + n == 0) *)
Local Ltac xorside :=
  repeat match goal with
  | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                    | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
  end; rewrite ?Z.lxor_0_r; lia.

(* the code points: the NEEDBITS(32) loop head, in()'s return, the loop exit (the check), the length store, the copy
   loop head *)
Definition sto_H : Z := (addr! (AddrU.f_inflateBack + 0x39c)).
Definition sto_R : Z := (addr! (AddrU.f_inflateBack + 0x3b0)).
Definition sto_E : Z := (addr! (AddrU.f_inflateBack + 0x3e4)).
Definition sto_L : Z := (addr! (AddrU.f_inflateBack + 0x3f8)).
Definition sto_C : Z := (addr! (AddrU.f_inflateBack + 0x408)).
Definition isH_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x39c))] [].
Definition isE_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x3e4))] [].
Definition isL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x3f8))] [].
Definition isC_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x408))] [].
Definition isD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition isI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition isF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

Lemma land24 : forall x, 0 <= x < 32 -> Z.land x 24 = x - Z.land x 7.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

(** BYTEBITS, bits <= 31: to the loop head (a1 = s8 = the rounded bits) *)
Lemma sto_bb_small : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 8 = zw hold -> getr R 25 = zw bits -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 32 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm STORED)) M s6u_rom) (mkst R' (zw sto_H) M s6u_rom)
    /\ getr R' 8 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 25 = zw (bits - Z.land bits 7)
    /\ getr R' 11 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [8; 11; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits H8 H24 Hh Hb.
  unfold pcb_arm, sto_H. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symex s6u_segs isH_C 10%nat [false] (@nil (option expr)) [(8, EVar 32%nat); (25, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 32)] NoRegions [hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x384))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (L24 : Z.land bits 24 = bits - Z.land bits 7) by (apply land24; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A, L24; reflexivity| exact Hfr].
Qed.

(** the loop: one byte from next, back to the head (bits <= 16) *)
Lemma sto_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 11 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_H) M s6u_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 11 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H8 H24 H11 H10 H9 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold sto_H. symex_pc_lit.
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  symex s6u_segs isH_C 20%nat [true; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (11, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^16); (35%nat, 17); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x39c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's last byte (bits = 24): to the check *)
Lemma sto_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold have nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw 24 -> getr R 11 = zw 24 -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ 24 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_H) M s6u_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ 24) /\ getr R' 25 = zw 32 /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold have nx byte H2 H8 H24 H11 H10 H9 HFR HFRa Hh Hhv Hnx Hby HnF Cnx Cby WN.
  unfold sto_H, sto_E. symex_pc_lit.
  symex s6u_segs isE_C 20%nat [true; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, ELit 24); (11, ELit 24); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^24); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; 0; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x39c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A;
          rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = 0 at the head: up to in()'s entry (a0 = in_desc, a1 = &next, ra = 0x3c4, s2 = bits) *)
Lemma sto_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 11 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 32 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw sto_H) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw sto_R /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [1; 10; 11; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H11 H10 H21 HFR HFRa Hb HCP CCP.
  unfold sto_H, sto_R. symex_pc_lit.
  symex s6u_segs isI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 32); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x39c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to the in_fail exit *)
Lemma sto_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw sto_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_R. symex_pc_lit.
  symex s6u_segs isF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3b0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes (next = INP): the byte, back to the head (bits <= 16, from s2) *)
Lemma sto_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_R) M s6u_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 11 = zw (bits + 8)
    /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H8 H24 H18 H10 H9 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold sto_R, sto_H. symex_pc_lit.
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  symex s6u_segs isH_C 20%nat [false; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (18, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^16); (35%nat, 17); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3b0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** ... its last byte (bits = 24): to the check *)
Lemma sto_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw 24 -> getr R 18 = zw 24 -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ 24 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_R) M s6u_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ 24) /\ getr R' 25 = zw 32 /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold n nx byte H2 H8 H24 H18 H10 H9 HFR HFRa Hh Hn Hnx Hby HnF Cnx Cby WN.
  unfold sto_R, sto_E. symex_pc_lit.
  symex s6u_segs isE_C 20%nat [false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, ELit 24); (18, ELit 24); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^24); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; 0; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3b0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the length check ((hold & 0xffff) == (hold >> 16) ^ 0xffff), passed: to the length store *)
Lemma sto_chk_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> cell s6u_segs M (FR + 48) 8 65535 ->
  exists R', msteps s6u_segs (mkst R (zw sto_E) M s6u_rom) (mkst R' (zw sto_L) M s6u_rom)
    /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold H2 H8 HFR HFRa Hh Hc C48.
  unfold sto_E, sto_L. symex_pc_lit.
  symex s6u_segs isL_C 10%nat [false] [RVal (ELit 65535)] [(2, EVar 32%nat); (8, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^64)] NoRegions [FR; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3e4))) M s6u_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hc.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** ... failed: strm->msg = "invalid stored block lengths", mode = BAD, to the dispatch *)
Lemma sto_chk_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
  (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 48) 8 65535 -> cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_E) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_3))
                                              (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP hold H2 H26 H8 HFR HFRa HS HSa HZ HZa Hh Hc HZF HZS HSF C48 CZ Cbad WS WZ.
  unfold sto_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex s6u_segs isD_C 20%nat [true] [RVal (ELit 65535); RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^63)]
    NoRegions [FR; S; hold; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3e4))) M s6u_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hc.
  exists R'. split; [unfold BAD; exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits >= 32 at the arm: BYTEBITS, then the same check (at 0x4f8) *)
Definition isB_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x4e4))] [].
Definition sto_B : Z := (addr! (AddrU.f_inflateBack + 0x4e4)).
Lemma sto_bb_big : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 8 = zw hold -> getr R 25 = zw bits -> 0 <= hold < 2 ^ 64 -> 32 <= bits < 64 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm STORED)) M s6u_rom) (mkst R' (zw sto_B) M s6u_rom)
    /\ getr R' 8 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 25 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [8; 11; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits H8 H24 Hh Hb.
  unfold pcb_arm, sto_B. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symex s6u_segs isB_C 10%nat [true] (@nil (option expr)) [(8, EVar 32%nat); (25, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 64)] NoRegions [hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x384))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split.
  { symex_reg HR (25%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
Lemma sto_bchk_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> cell s6u_segs M (FR + 48) 8 65535 ->
  exists R', msteps s6u_segs (mkst R (zw sto_B) M s6u_rom) (mkst R' (zw sto_L) M s6u_rom)
    /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold H2 H8 HFR HFRa Hh Hc C48.
  unfold sto_B, sto_L. symex_pc_lit.
  symex s6u_segs isL_C 10%nat [true] [RVal (ELit 65535)] [(2, EVar 32%nat); (8, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^64)] NoRegions [FR; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4e4))) M s6u_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hc.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
Lemma sto_bchk_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
  (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 48) 8 65535 -> cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_B) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_3))
                                              (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP hold H2 H26 H8 HFR HFRa HS HSa HZ HZa Hh Hc HZF HZS HSF C48 CZ Cbad WS WZ.
  unfold sto_B, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex s6u_segs isD_C 20%nat [false] [RVal (ELit 65535); RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^63)]
    NoRegions [FR; S; hold; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4e4))) M s6u_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hc.
  exists R'. split; [unfold BAD; exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the length store: length = hold & 0xffff (s0 and state+92); on to the copy loop, or (length = 0) the end *)
Lemma sto_len : forall (M : word -> option byte) (R : bvmap 5 word) (S hold : Z),
  getr R 19 = zw S -> getr R 8 = zw hold -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hold < 2 ^ 64 ->
  hold mod 2 ^ 16 <> 0 ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_L) M s6u_rom)
                (mkst R' (zw sto_C) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) s6u_rom)
    /\ getr R' 8 = zw (hold mod 2 ^ 16) /\ (forall q, reg_in q [8]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold H26 H8 HS HSa Hh Hz WS.
  unfold sto_L, sto_C. symex_pc_lit.
  symex s6u_segs isC_C 10%nat [false] (@nil (option expr)) [(19, EVar 32%nat); (8, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^64)] NoRegions [S; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3f8))) M s6u_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hz.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
Lemma sto_len0 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hold < 2 ^ 64 -> hold mod 2 ^ 16 = 0 ->
  (S + 112 <= FR \/ FR + 256 <= S) -> cell s6u_segs M (FR + 40) 8 TYPE ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_L) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16)))
                                              (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6u_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw 0 /\ getr R' 11 = zw TYPE /\ getr R' 24 = getr R 24
    /\ (forall q, reg_in q [8; 11; 26; 25; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold H2 H26 H8 HFR HFRa HS HSa Hh Hz HSF C40 WS.
  unfold sto_L, pcb_disp. symex_pc_lit. unfold TYPE in C40.
  symex s6u_segs isD_C 20%nat [true] [RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64)] NoRegions [FR; S; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x3f8))) M s6u_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hz.
  exists R'. split; [unfold TYPE; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** ** The copy loop (0x41c): PULL, ROOM, memcpy(put, next, min(length, have, left)) *)
Definition sto_P : Z := (addr! (AddrU.f_inflateBack + 0x41c)).    (* the left check *)
Definition sto_IR : Z := (addr! (AddrU.f_inflateBack + 0x418)).   (* in()'s return *)
Definition sto_MR : Z := (addr! (AddrU.f_inflateBack + 0x450)).   (* memcpy's return *)
Definition sto_OR : Z := (addr! (AddrU.f_inflateBack + 0x4cc)).   (* out()'s return *)
Definition icP_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x41c))] [].
Definition icM_C : cfg := CFG [] [] [] [AddrU.f_memcpy] [].
Definition icO_C : cfg := CFG [] [] [ELit AddrU.f_ib_out] [AddrU.f_ib_out] [].
Definition icL_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma sto_c_go : forall (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 10 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw sto_C) M s6u_rom) (mkst R' (zw sto_P) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R have H10 Hh. unfold sto_C, sto_P. symex_pc_lit.
  symex s6u_segs icP_C 5%nat [true] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x408))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma sto_c_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw sto_C) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw sto_IR
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H10 H21 HFR HFRa HCP CCP.
  unfold sto_C, sto_IR. symex_pc_lit.
  symex s6u_segs isI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x408))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma sto_ir_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw sto_IR) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_IR. symex_pc_lit.
  symex s6u_segs isF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x418))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma sto_ir_go : forall (M : word -> option byte) (R : bvmap 5 word) (n : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw sto_IR) M s6u_rom) (mkst R' (zw sto_P) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R n H10 Hn. unfold sto_IR, sto_P. symex_pc_lit.
  symex s6u_segs icP_C 5%nat [false] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [n] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x418))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** left <> 0: copy = min(length, have, left), up to memcpy(put, next, copy) (s2 = have, s7 = copy) *)
Lemma sto_p_copy : forall (M : word -> option byte) (R : bvmap 5 word) (FR len have left PP nx : Z),
  getr R 2 = zw FR -> getr R 8 = zw len -> getr R 10 = zw have -> getr R 20 = zw left -> getr R 24 = zw PP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < len < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 ->
  0 < PP < 2 ^ 63 -> 0 < nx < 2 ^ 63 -> cell s6u_segs M (FR + 144) 8 nx ->
  exists R', msteps s6u_segs (mkst R (zw sto_P) M s6u_rom) (mkst R' (zw AddrU.f_memcpy) M s6u_rom)
    /\ getr R' 10 = zw PP /\ getr R' 11 = zw nx /\ getr R' 12 = zw (Z.min (Z.min len have) left)
    /\ getr R' 1 = zw sto_MR /\ getr R' 8 = zw (Z.min (Z.min len have) left) /\ getr R' 18 = zw have
    /\ getr R' 26 = zw (Z.min (Z.min len have) left)
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR len have left PP nx H2 H8 H10 H19 H27 HFR HFRa HL Hh Hl HPP Hnx Cnx.
  unfold sto_P, sto_MR. symex_pc_lit.
  destruct (Z_lt_le_dec len have) as [D1|D1]; destruct (Z_lt_le_dec (Z.min len have) left) as [D2|D2].
  - rewrite (Z.min_l len have) in D2 |- * by lia. rewrite (Z.min_l len left) by lia.
    symex s6u_segs icM_C 20%nat [false; true; true] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x41c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_l len have) in D2 |- * by lia. rewrite (Z.min_r len left) by lia.
    symex s6u_segs icM_C 20%nat [false; true; false] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x41c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r len have) in D2 |- * by lia. rewrite (Z.min_l have left) by lia.
    symex s6u_segs icM_C 20%nat [false; false; true] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x41c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r len have) in D2 |- * by lia. rewrite (Z.min_r have left) by lia.
    symex s6u_segs icM_C 20%nat [false; false; false] [RVal (EVar 37%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FR; len; have; left; PP; nx] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x41c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** left = 0 (ROOM): left = wsize, put = window, whave = wsize, up to out(out_desc, window, wsize) (s4 = have) *)
Lemma sto_p_out : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws have : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw have -> getr R 20 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= have < 2 ^ 31 -> (S + 88 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 88) 8 W ->
  cell s6u_segs M (FR + 80) 8 CP -> cell s6u_segs M (FR + 88) 8 AddrU.f_ib_out ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_P) M s6u_rom)
                (mkst R' (zw AddrU.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw sto_OR
    /\ getr R' 20 = zw ws /\ getr R' 24 = zw W /\ getr R' 21 = zw have
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 20; 21; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws have H2 H26 H10 H19 HFR HFRa HS HSa HCP HW Hws Hh HSF Cws CW CCP Cout WS.
  unfold sto_P, sto_OR. symex_pc_lit.
  symex s6u_segs icO_C 20%nat [true] [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit AddrU.f_ib_out)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, EVar 34%nat); (20, ELit 0)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [FR; S; have; 0; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x41c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() said stop: ret = Z_BUF_ERROR, to inf_leave (a0 = have again) *)
Lemma sto_or_stop : forall (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 10 = zw 1 -> getr R 21 = zw have -> 0 <= have < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw sto_OR) M s6u_rom) (mkst R' (zw pcb_leave) M s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-5) /\ getr R' 10 = zw have
    /\ (forall q, reg_in q [10; 18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R have H10 H20 Hh. unfold sto_OR, pcb_leave. symex_pc_lit.
  symex s6u_segs icL_C 10%nat [true] (@nil (option expr)) [(10, ELit 1); (21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4cc))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** memcpy's return: next += copy, put += copy, have / left / length -= copy; on round, or (length = 0) the end:
    hold = bits = 0, mode = TYPE, to the dispatch *)
Lemma sto_m_back : forall (M : word -> option byte) (R : bvmap 5 word) (FR S cp len have left PP nx : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw cp -> getr R 18 = zw have -> getr R 20 = zw left ->
  getr R 26 = zw cp -> getr R 24 = zw PP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < cp <= len -> len < 65536 -> cp <= have < 2 ^ 31 -> cp <= left < 2 ^ 31 ->
  0 < PP -> PP + left < 2 ^ 63 -> 0 < nx -> nx + have < 2 ^ 63 -> cp < len ->
  (S + 112 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M (S + 108) 4 len ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_MR) M s6u_rom)
                (mkst R' (zw sto_C) (wbytes (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + cp)))
                                            (zw (S + 108)) (Z_to_le_bytes 4 (len - cp))) s6u_rom)
    /\ getr R' 10 = zw (have - cp) /\ getr R' 20 = zw (left - cp) /\ getr R' 8 = zw (len - cp)
    /\ getr R' 24 = zw (PP + cp)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 20; 26; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S cp len have left PP nx H2 H26 H8 H18 H19 H23 H27 HFR HFRa HS HSa Hcp HL Hh Hl HPP HPl Hnx Hnh Hlt
    HSF Cnx Clen WN WS.
  unfold sto_MR, sto_C. symex_pc_lit.
  symex s6u_segs isC_C 30%nat [false; false; false; false; true] [RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (20, EVar 36%nat); (26, EVar 34%nat);
     (24, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
     (40%nat, 65536)]
    NoRegions [FR; S; cp; have; left; 0; PP; nx; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x450))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try xorside.
  exists R'. split; [rewrite ?szwrap32_small in Hms by lia; rewrite ?Z.add_opp_r in Hms; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
Lemma sto_m_end : forall (M : word -> option byte) (R : bvmap 5 word) (FR S cp have left PP nx : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw cp -> getr R 18 = zw have -> getr R 20 = zw left ->
  getr R 26 = zw cp -> getr R 24 = zw PP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < cp < 65536 -> cp <= have < 2 ^ 31 -> cp <= left < 2 ^ 31 ->
  0 < PP -> PP + left < 2 ^ 63 -> 0 < nx -> nx + have < 2 ^ 63 ->
  (S + 112 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M (S + 108) 4 cp -> cell s6u_segs M (FR + 40) 8 TYPE ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw sto_MR) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + cp)))
                                                       (zw (S + 108)) (Z_to_le_bytes 4 0))
                                               (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6u_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw 0 /\ getr R' 11 = zw TYPE /\ getr R' 24 = zw (PP + cp)
    /\ getr R' 10 = zw (have - cp) /\ getr R' 20 = zw (left - cp)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 20; 26; 25; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S cp have left PP nx H2 H26 H8 H18 H19 H23 H27 HFR HFRa HS HSa Hcp Hh Hl HPP HPl Hnx Hnh
    HSF Cnx Clen C40 WN WS.
  unfold sto_MR, pcb_disp. symex_pc_lit. unfold TYPE in C40.
  symex s6u_segs isD_C 40%nat [false; false; false; false; false]
    [RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (20, EVar 36%nat); (26, EVar 34%nat);
     (24, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 65536); (35%nat, 2^31); (36%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63)]
    NoRegions [FR; S; cp; have; left; 0; PP; nx] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x450))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try xorside.
  exists R'. split; [rewrite ?szwrap32_small in Hms by lia; rewrite ?Z.add_opp_r, ?Z.sub_diag in Hms; unfold TYPE; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() went on: copy = min(length, have, wsize), up to memcpy(window, next, copy) *)
Lemma sto_or_copy : forall (M : word -> option byte) (R : bvmap 5 word) (FR len have ws W nx : Z),
  getr R 2 = zw FR -> getr R 8 = zw len -> getr R 10 = zw 0 -> getr R 21 = zw have -> getr R 20 = zw ws ->
  getr R 24 = zw W ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < len < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < ws < 2 ^ 31 ->
  0 < W < 2 ^ 63 -> 0 < nx < 2 ^ 63 -> cell s6u_segs M (FR + 144) 8 nx ->
  exists R', msteps s6u_segs (mkst R (zw sto_OR) M s6u_rom) (mkst R' (zw AddrU.f_memcpy) M s6u_rom)
    /\ getr R' 10 = zw W /\ getr R' 11 = zw nx /\ getr R' 12 = zw (Z.min (Z.min len have) ws)
    /\ getr R' 1 = zw sto_MR /\ getr R' 8 = zw (Z.min (Z.min len have) ws) /\ getr R' 18 = zw have
    /\ getr R' 26 = zw (Z.min (Z.min len have) ws)
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR len have ws W nx H2 H8 H10 H20 H19 H27 HFR HFRa HL Hh Hl HW Hnx Cnx.
  unfold sto_OR, sto_MR. symex_pc_lit.
  destruct (Z_lt_le_dec len have) as [D1|D1].
  - rewrite (Z.min_l len have) by lia.
    destruct (Z_lt_le_dec len ws) as [D2|D2].
    + rewrite (Z.min_l len ws) by lia.
      symex s6u_segs icM_C 20%nat [false; false; true] [RVal (EVar 37%nat)]
        [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
        NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
        (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4cc))) M s6u_rom) R' HR Hfr Hms.
      all: try side.
      exists R'. split; [exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (8%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
    + rewrite (Z.min_r len ws) by lia.
      symex s6u_segs icM_C 20%nat [false; false; false] [RVal (EVar 37%nat)]
        [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
        NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
        (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4cc))) M s6u_rom) R' HR Hfr Hms.
      all: try side.
      exists R'. split; [exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (8%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - rewrite (Z.min_r len have) by lia.
    destruct (Z_lt_le_dec have ws) as [D2|D2].
    + rewrite (Z.min_l have ws) by lia.
      symex s6u_segs icM_C 20%nat [false; true; true] [RVal (EVar 37%nat)]
        [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
        NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
        (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4cc))) M s6u_rom) R' HR Hfr Hms.
      all: try side.
      exists R'. split; [exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (8%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
    + rewrite (Z.min_r have ws) by lia.
      symex s6u_segs icM_C 20%nat [false; true; false] [RVal (EVar 37%nat)]
        [(2, EVar 32%nat); (8, EVar 33%nat); (10, ELit 0); (21, EVar 34%nat); (20, EVar 35%nat); (24, EVar 36%nat)]
        [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
        NoRegions [FR; len; have; ws; W; nx] NoVals F0 F0'
        (mkst R (zw (addr! (AddrU.f_inflateBack + 0x4cc))) M s6u_rom) R' HR Hfr Hms.
      all: try side.
      exists R'. split; [exact Hms|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (8%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia|].
      first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
