(* E24b, IbA_Dist2 (          ): the distance code's first level (infback.c [:520-526];          0xd44 the setup:
   distbits (at most 31) into a2, bits into s2; 0xd5c the loop head, 0xe78 here, in()'s return at 0xdb8). The same
   shape as IbA_LenSym1 with distcode (state + 112) and distbits (state + 124, through the frame's cell at + 56). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Dist1.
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

Local Ltac dd_side TAB :=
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

Definition dd_H : Z := (addr! (AddrU.f_inflateBack + 0xd24)).
Definition dd_B : Z := (addr! (AddrU.f_inflateBack + 0xe40)).
Definition dd_R : Z := (addr! (AddrU.f_inflateBack + 0xd80)).
Definition ddH_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xd24))] [].
Definition ddB_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xe40))] [].
Definition ddI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition ddF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** the setup: distbits (at most 31) into a2, bits into s2 *)
Lemma dd_setup : forall (M : word -> option byte) (R : bvmap 5 word) (FR S bits db : Z),
  getr R 2 = zw FR -> getr R 25 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= bits < 64 -> 0 <= db <= 31 ->
  cell s6u_segs M (FR + 56) 8 (S + 140) -> cell s6u_segs M (S + 140) 4 db ->
  exists R', msteps s6u_segs (mkst R (zw dd_S) M s6u_rom) (mkst R' (zw dd_H) M s6u_rom)
    /\ getr R' 12 = zw db /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [11; 12; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S bits db H2 H24 HFR HFRa HS HS2 HSa Hb Hdb C56 C124.
  unfold dd_S, dd_H. symex_pc_lit.
  symex s6u_segs ddH_C 10%nat [false] [RVal (EAdd (EVar 33%nat) (ELit 140)); RVal (EVar 35%nat)]
    [(2, EVar 32%nat); (25, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 64); (35%nat, 32)]
    NoRegions [FR; S; bits; db] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xd0c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's head to here, no byte needed: a1 = the table, a2 = here, s7 = here >> 8, s9 = here.bits, a3 = 1 *)
Lemma dd_hit1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n hold bits db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 12 = zw db ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell s6u_segs M (S + 128) 8 A -> cells s6u_segs M A 4 4 n tab -> (forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32) ->
  code_bits (tab (BITSv hold db)) <= bits ->
  exists R', msteps s6u_segs (mkst R (zw dd_H) M s6u_rom) (mkst R' (zw dd_B) M s6u_rom)
    /\ getr R' 11 = zw A /\ getr R' 12 = zw (tab (BITSv hold db)) /\ getr R' 26 = zw (tab (BITSv hold db) / 2 ^ 8)
    /\ getr R' 27 = zw (code_bits (tab (BITSv hold db))) /\ getr R' 13 = zw 1
    /\ (forall q, reg_in q [11; 12; 13; 14; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n hold bits db tab H26 H8 H18 H12 HS HS2 HSa HA HAn Hh Hb Hdb Hix C112 TAB TABr Hcb.
  unfold dd_H, dd_B. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  assert (Bi15 : 2 ^ db <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv hold db) ltac:(lia)) as Ce.
  pose proof (code_val_range (tab (BITSv hold db))) as Rv. pose proof (clo_range (tab (BITSv hold db))) as Rl.
  symex s6u_segs ddB_C 24%nat [false; false; true]
    [RVal (EVar 33%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(19, EVar 32%nat); (8, EVar 34%nat); (18, EVar 35%nat); (12, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 16); (37%nat, 65536); (38%nat, 65536)]
    NoRegions [S; A; hold; bits; db; code_val (tab (BITSv hold db)); clo (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xd24))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (dd_side TAB).
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DDH1" G end.
  assert (Ec : cent (tab (BITSv hold db)) = tab (BITSv hold db)) by (unfold cent; apply Z.mod_small; lia).
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; rewrite cent_reasm, Ec; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; rewrite cent_reasm, cent_bits; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; destruct (Z.ltb_spec 0 A); [reflexivity | lia]|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's head back to itself with one byte from next (bits < here.bits) *)
Lemma dd_pull1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S A n hold bits db have nx byte : Z)
                        (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 12 = zw db -> getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= db <= 15 -> BITSv hold db < n ->
  0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) ->
  cell s6u_segs M (FR + 56) 8 (S + 140) -> cell s6u_segs M (S + 140) 4 db ->
  cell s6u_segs M (S + 128) 8 A -> cells s6u_segs M A 4 4 n tab -> (forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  bits < code_bits (tab (BITSv hold db)) ->
  exists R', msteps s6u_segs (mkst R (zw dd_H) M s6u_rom)
                (mkst R' (zw dd_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 25 = zw (bits + 8)
    /\ getr R' 12 = zw db /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 14; 18; 26; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S A n hold bits db have nx byte tab H2 H26 H8 H18 H24 H12 H10 H9 HFR HFRa HS HS2 HSa HA HAn Hh Hb Hdb
    Hix Hhv Hnx Hby DfS DnF C56 C124 C112 TAB TABr Cnx Cby WN Hcb.
  unfold dd_H. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  assert (Bi15 : 2 ^ db <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv hold db) ltac:(lia)) as Ce.
  pose proof (code_val_range (tab (BITSv hold db))) as Rv. pose proof (clo_range (tab (BITSv hold db))) as Rl.
  symex s6u_segs ddH_C 40%nat [false; false; false; true; false; false; true]
    [RVal (EVar 33%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EAdd (EVar 42%nat) (ELit 140)); RVal (EVar 36%nat)]
    [(2, EVar 39%nat); (19, EVar 42%nat); (8, EVar 34%nat); (18, EVar 35%nat); (25, EVar 35%nat); (12, EVar 36%nat);
     (10, EVar 43%nat); (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 16); (37%nat, 65536); (38%nat, 65536);
     (39%nat, 2^63); (40%nat, 2^63); (41%nat, 256); (42%nat, 2^63); (43%nat, 2^31)]
    NoRegions [S; A; hold; bits; db; code_val (tab (BITSv hold db)); clo (tab (BITSv hold db)); FR; nx; byte; S; have]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xd24))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (dd_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDP1" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the decode needs a byte and have = 0: up to in()'s entry (ra = 0xdb8) *)
Lemma dd_call1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP A n hold bits db : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 12 = zw db ->
  getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell s6u_segs M (S + 128) 8 A -> cells s6u_segs M A 4 4 n tab -> (forall i, 0 <= i < n -> 0 <= tab i < 2 ^ 32) ->
  cell s6u_segs M (FR + 136) 8 CP ->
  bits < code_bits (tab (BITSv hold db)) ->
  exists R', msteps s6u_segs (mkst R (zw dd_H) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw dd_R
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP A n hold bits db tab H2 H26 H8 H18 H12 H10 H21 HFR HFRa HS HS2 HSa HCP HA HAn Hh Hb Hdb Hix C112
    TAB TABr C136 Hcb.
  unfold dd_H, dd_R. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  assert (Bi15 : 2 ^ db <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  pose proof (TABr (BITSv hold db) ltac:(lia)) as Ce.
  pose proof (code_val_range (tab (BITSv hold db))) as Rv. pose proof (clo_range (tab (BITSv hold db))) as Rl.
  symex s6u_segs ddI_C 30%nat [false; false; false; false]
    [RVal (EVar 33%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 40%nat)]
    [(19, EVar 32%nat); (8, EVar 34%nat); (18, EVar 35%nat); (12, EVar 36%nat); (2, EVar 39%nat); (10, ELit 0);
     (22, ELit AddrU.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 16); (37%nat, 65536); (38%nat, 65536);
     (39%nat, 2^63); (40%nat, 2^63)]
    NoRegions [S; A; hold; bits; db; code_val (tab (BITSv hold db)); clo (tab (BITSv hold db)); FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xd24))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (dd_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDC1" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma dd_ret1_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw dd_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dd_R. symex_pc_lit.
  symex s6u_segs ddF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xd80))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dd_R_ret : ret_ok (zw dd_R).
Proof. unfold dd_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
