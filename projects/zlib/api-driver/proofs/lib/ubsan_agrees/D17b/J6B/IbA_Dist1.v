(* E24b, IbA_Dist1 (          ): a length symbol's extra bits (infback.c [:511-519];          0xca4 the symbol's end,
   0xcb8 extra = op & 15 to state + 100, the NEEDBITS(extra) loop at 0xccc with in() at 0xcd8, 0xd20 length +=
   BITS(extra), 0xd44 the distance code's setup). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_LenSym2.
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

(* the code points: the extra loop's head, in()'s return there, length += BITS(extra), the distance code's setup *)
Definition dx_L : Z := (addr! (AddrU.f_inflateBack + 0xc94)).
Definition dx_R : Z := (addr! (AddrU.f_inflateBack + 0xca4)).
Definition dx_A : Z := (addr! (AddrU.f_inflateBack + 0xce8)).
Definition dd_S : Z := (addr! (AddrU.f_inflateBack + 0xd0c)).
Definition dxL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xc94))] [].
Definition dxA_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xce8))] [].
Definition ddS_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xd0c))] [].
Definition dxI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition dxF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** a length symbol, extra = 0: to the distance code's setup *)
Lemma de_x0 : forall (M : word -> option byte) (R : bvmap 5 word) (S op : Z),
  getr R 19 = zw S -> getr R 13 = zw op ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
  Z.land op 15 = 0 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 0)) s6u_rom)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op H26 H13 HS HS2 HSa Hop H32 H64 H15 WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  unfold ls_E, dd_S. symex_pc_lit.
  symex s6u_segs ddS_C 12%nat [false; false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (13, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 256)]
    NoRegions [S; op] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *. all: rewrite ?H15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DX0" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** extra > 0 and bits >= extra: to length += BITS(extra) (a3 = extra) *)
Lemma de_xb : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 13 = zw op -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
  0 < Z.land op 15 <= bits -> 0 <= bits < 64 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6u_rom)
    /\ getr R' 13 = zw (Z.land op 15)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H13 H24 HS HS2 HSa Hop H32 H64 H15 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold ls_E, dx_A. symex_pc_lit.
  symex s6u_segs dxA_C 12%nat [false; false; false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (13, EVar 33%nat); (25, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 64)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits < extra: to the extra loop's head (s2 = bits) *)
Lemma de_xl : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 13 = zw op -> getr R 25 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
  0 <= bits < Z.land op 15 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6u_rom)
    /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [11; 13; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H13 H24 HS HS2 HSa Hop H32 H64 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold ls_E, dx_L. symex_pc_lit.
  symex s6u_segs dxL_C 12%nat [false; false; false; false; false] (@nil (option expr))
    [(19, EVar 32%nat); (13, EVar 33%nat); (25, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 16)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the extra loop: one byte from next, then the head again (s2 + 8 < extra) *)
Lemma dx_pull_loop : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> bits + 8 < ex ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) -> (nx + 1 <= S \/ S + 7176 <= nx) ->
  cell s6u_segs M (S + 116) 4 ex -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dx_L) M s6u_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 25 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex H2 H26 H8 H18 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hlt
    DfS DnF DnS Cex Cnx Cby WN.
  unfold dx_L. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs dxL_C 30%nat [true; false; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (25, EVar 35%nat); (10, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 16)]
    NoRegions [FR; S; hold; bits; have; nx; byte; ex] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc94))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the extra loop's last byte (extra <= s2 + 8): to length += BITS(extra) (a3 = extra) *)
Lemma dx_pull_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 8 = zw hold -> getr R 18 = zw bits -> getr R 25 = zw bits ->
  getr R 10 = zw have -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> ex <= bits + 8 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (nx + 1 <= FR \/ FR + 256 <= nx) -> (nx + 1 <= S \/ S + 7176 <= nx) ->
  cell s6u_segs M (S + 116) 4 ex -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dx_L) M s6u_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ getr R' 13 = zw ex
    /\ (forall q, reg_in q [8; 10; 11; 12; 13; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex H2 H26 H8 H18 H24 H10 H9 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hle
    DfS DnF DnS Cex Cnx Cby WN.
  unfold dx_L, dx_A. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex s6u_segs dxA_C 30%nat [true; false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat);
                                                                   RVal (EVar 39%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (8, EVar 34%nat); (18, EVar 35%nat); (25, EVar 35%nat); (10, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256);
     (39%nat, 16)]
    NoRegions [FR; S; hold; bits; have; nx; byte; ex] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc94))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the extra loop with have = 0: up to in()'s entry (ra = 0xcdc) *)
Lemma dx_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw dx_L) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw dx_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H10 H21 HFR HFRa HCP C136.
  unfold dx_L, dx_R. symex_pc_lit.
  symex s6u_segs dxI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc94))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma dx_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw dx_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dx_R. symex_pc_lit.
  symex s6u_segs dxF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xca4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dx_R_ret : ret_ok (zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** length += BITS(extra), DROPBITS(extra): to the distance code's setup *)
Lemma dx_add : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits ex len : Z),
  getr R 19 = zw S -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 13 = zw ex ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= ex <= 15 -> ex <= bits < 64 -> 0 <= len < 2 ^ 16 ->
  cell s6u_segs M (S + 108) 4 len ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dx_A) M s6u_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + BITSv hold ex))) s6u_rom)
    /\ getr R' 8 = zw (hold / 2 ^ ex) /\ getr R' 25 = zw (bits - ex)
    /\ (forall q, reg_in q [8; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits ex len H26 H8 H24 H13 HS HS2 HSa Hh Hex Hb Hlen Clen WS.
  pose proof (BITSv_bound hold ex ltac:(lia)) as Bi.
  assert (P15 : 2 ^ ex <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Eb : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) = BITSv hold ex)
    by (rewrite Z.land_comm; apply idx0_probe; lia).
  unfold dx_A, dd_S. symex_pc_lit.
  symex s6u_segs ddS_C 14%nat (@nil bool) [RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (8, EVar 33%nat); (25, EVar 34%nat); (13, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 16); (37%nat, 2^16)]
    NoRegions [S; hold; bits; ex; 0; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xce8))) M s6u_rom) R' HR Hfr Hms.
  all: rewrite ?Eb in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXA" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
