(* ZIB_P, IbA_Cl8p (mmap-port): the P twin of             (       ), re-cut on the plain image's code: the tables'
   returns (           +0x5a8 after inflate_table(LENS), +0x8c0 after inflate_table(DISTS)): a refusal is "invalid
   literal/lengths set" (+0x5ac) / "invalid distances set" (+0x8c4) through the message tail +0xdc0 (s8 = 24 again);
   LENS accepted: distcode = next, distbits = 6, inflate_table(DISTS, lens + nlen, ndist, &next, &distbits, work) at
   +0x8bc (s0 = &next and s8 = work from the LENS call); DISTS accepted: mode = LEN, s8 = 24, into LEN's arm at +0x8ec
   (no dispatch: s0 = &next and s9 = in()'s descriptor stay). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Cl7p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x82c .. + 0x8a4,
   + 0x114): the state is s3 (x19) and strm s11 (x27); s8 stays state->lens (no `x24 = 24` part after a
   message or at LEN's entry); &distbits comes from 24(sp) (1.3.1: 8(sp)); work is s9 (x25) *)
Definition clD8_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clIT8_C : cfg := CFG [] [] [] [AddrP.f_inflate_table] [].
Definition clLEN_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x8a4))] [].

(** inflate_table(LENS) refused (1 or -1): "invalid literal/lengths set", mode = BAD, a0 = mode, to the dispatch *)
Lemma cl_tab_lret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt -> (rt = 1 \/ rt = -1) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_LR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_6))   (* 1.4 number *)
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt H2 H26 H9 H10 Hrt HFR HFRa HS HSa HZ HZa D1 D2 Cbad WZ WM.
  unfold cl_LR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex DPImg.psegs clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 1)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-LB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-LB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(DISTS) refused (1 or -1): "invalid distances set", mode = BAD, a0 = mode, to the dispatch *)
Lemma cl_tab_dret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt -> (rt = 1 \/ rt = -1) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_DR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_8))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP rt H2 H26 H9 H10 Hrt HFR HFRa HS HSa HZ HZa D1 D2 Cbad WZ WM.
  unfold cl_DR, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  destruct Hrt as [-> | ->].
  - symex DPImg.psegs clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit 1)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs clD8_C 20%nat [false] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat); (10, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DB2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(LENS) accepted: distcode = next, distbits = 6, then inflate_table(DISTS, lens + nlen, ndist, &next
    (s0), &distbits (FR + 24), work (s9)), ra = cl_DR *)
Lemma cl_tab_dcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S nl nd nxp : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 8 = zw (S + 160) ->
  getr R 25 = zw (S + 808) -> getr R 10 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> 257 <= nl <= 286 -> 1 <= nd <= 30 -> 0 <= nxp < 2 ^ 64 ->
  cell DPImg.psegs M (S + 160) 8 nxp -> cell DPImg.psegs M (S + 148) 4 nl -> cell DPImg.psegs M (S + 152) 4 nd ->
  cell DPImg.psegs M (FR + 24) 8 (S + 140) ->
  (forall x : word, S + 128 <= bv_unsigned x < S + 144 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_LR) M s6p_rom)
    (mkst R' (zw AddrP.f_inflate_table)
       (wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 nxp)) (zw (S + 140)) (Z_to_le_bytes 4 6)) s6p_rom)
    /\ getr R' 10 = zw 2 /\ getr R' 11 = zw (S + 168 + 2 * nl) /\ getr R' 12 = zw nd /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 140) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw cl_DR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S nl nd nxp H2 H26 H23 H8 H24 H10 HFR HFRa HS HS2 HSa DfS Hnl Hnd Hnx C144 C132 C136 C8 WS.
  unfold cl_LR. symex_pc_lit.
  symex DPImg.psegs clIT8_C 30%nat [true]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EAdd (EVar 33%nat) (ELit 140))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (8, EAdd (EVar 33%nat) (ELit 160));
     (25, EAdd (EVar 33%nat) (ELit 808)); (10, ELit 0)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 287); (36%nat, 31)]
    NoRegions [FR; S; nxp; nl; nd] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x82c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; lia|].
  split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table(DISTS) accepted: mode = LEN (BAD - 9 off FR + 96), a0 = LEN, into LEN's arm *)
Lemma cl_tab_dret_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_DR) M s6p_rom)
    (mkst R' (zw (pcb_arm LEN)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
    /\ getr R' 10 = zw LEN
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 H10 HFR HFRa HS HSa Cbad WM.
  unfold cl_DR, pcb_arm. cbn [Z.eqb Pos.eqb LEN TABLE STORED TYPE]. symex_pc_lit. unfold BAD, LEN in *.
  symex DPImg.psegs clLEN_C 20%nat [true] [RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x87c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
