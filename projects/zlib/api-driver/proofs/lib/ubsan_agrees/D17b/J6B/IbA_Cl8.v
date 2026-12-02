(* E24b, IbA_Cl8 (       ): the tables' returns (         0x9a0 after inflate_table(LENS), 0xa04 after
   inflate_table(DISTS)): a refusal is "invalid literal/lengths set" / "invalid distances set" (0x37c -> dispatch);
   LENS accepted: distcode = next, distbits = 6, inflate_table(DISTS, lens + nlen, ndist, &next, &distbits, work);
   DISTS accepted: mode = LEN, a0 = have, LEN's arm at 0xa24. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Cl7.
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

(** inflate_table(LENS) refused (1 or -1): "invalid literal/lengths set" *)
Lemma cl_tab_lret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw rt -> getr R 18 = zw hv ->
  (rt = 1 \/ rt = -1) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hv < 2 ^ 31 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_LR) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_6))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 10 = zw hv /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt hv H2 H26 H10 H18 Hrt HFR HFRa HS HSa HZ HZa Hhv D1 D2 CZ Cbad WZ WM.
  unfold cl_LR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex s6u_segs clD_C 20%nat [false] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 1); (18, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63)]
      NoRegions [FR; S; hv; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x97c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs clD_C 20%nat [false] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit (-1)); (18, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63)]
      NoRegions [FR; S; hv; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x97c))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(DISTS) refused (1 or -1): "invalid distances set" *)
Lemma cl_tab_dret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw rt -> getr R 18 = zw hv ->
  (rt = 1 \/ rt = -1) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hv < 2 ^ 31 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_DR) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_8))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 10 = zw hv /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt hv H2 H26 H10 H18 Hrt HFR HFRa HS HSa HZ HZa Hhv D1 D2 CZ Cbad WZ WM.
  unfold cl_DR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex s6u_segs clD_C 20%nat [false] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 1); (18, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63)]
      NoRegions [FR; S; hv; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x9e0))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs clD_C 20%nat [false] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit (-1)); (18, EVar 34%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63)]
      NoRegions [FR; S; hv; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x9e0))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(LENS) accepted: distcode = next, distbits = 6, then inflate_table(DISTS, lens + nlen, ndist,
    &next, &distbits, work) (ra = 0xa04) *)
Lemma cl_tab_dcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S nl nd nxp hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw 0 -> getr R 18 = zw hv ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= nl <= 286 -> 0 <= nd <= 30 -> 0 <= nxp < 2 ^ 63 -> 0 <= hv < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (S + 160) 8 nxp -> cell s6u_segs M (S + 148) 4 nl -> cell s6u_segs M (S + 152) 4 nd ->
  cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  cell s6u_segs M (FR + 32) 8 (S + 160) -> cell s6u_segs M (FR + 56) 8 (S + 140) ->
  cell s6u_segs M (FR + 24) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_LR) M s6u_rom)
    (mkst R' (zw AddrU.f_inflate_table)
       (wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 nxp)) (zw (S + 140)) (Z_to_le_bytes 4 6)) s6u_rom)
    /\ getr R' 10 = zw 2 /\ getr R' 11 = zw (S + 168 + 2 * nl) /\ getr R' 12 = zw nd /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 140) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw cl_DR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S nl nd nxp hv H2 H26 H10 H18 HFR HFRa HS HS2 HSa Hnl Hnd Hnx Hhv DfS OS Rod C144 C132 C136 C120
    C128 C32 C56 C24 WS.
  unfold cl_LR, cl_DR. symex_pc_lit.
  symex s6u_segs clIT_C 40%nat [true; false; false]
    [RVal (EVar 36%nat); RVal (EVar 34%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EVar 35%nat);
     RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (EAdd (EVar 33%nat) (ELit 160)); RVal (EAdd (EVar 33%nat) (ELit 140));
     RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0); (18, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 287); (35%nat, 31); (36%nat, 2^63); (37%nat, 2^31)]
    NoRegions [FR; S; nl; nd; nxp; hv] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x97c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DC" G end.
  match type of Hms with ?T => idtac "HMS-DC" T end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(DISTS) accepted: mode = LEN, a0 = have, into LEN's arm *)
Lemma cl_tab_dret_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw 0 -> getr R 18 = zw hv ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hv < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_DR) M s6u_rom)
    (mkst R' (zw (pcb_arm LEN)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6u_rom)
    /\ getr R' 10 = zw hv
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hv H2 H26 H10 H18 HFR HFRa HS HS2 HSa Hhv DfS OS Rod Cbad WM.
  unfold cl_DR, pcb_arm. cbn [Z.eqb Pos.eqb LEN TABLE STORED TYPE]. symex_pc_lit. unfold BAD, LEN in *.
  symex s6u_segs clLEN_C 20%nat [true] [RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31)]
    NoRegions [FR; S; hv] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x9e0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DO" G end.
  match type of Hms with ?T => idtac "HMS-DO" T end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
