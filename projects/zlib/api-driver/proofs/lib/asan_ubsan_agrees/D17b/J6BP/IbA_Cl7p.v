(* ZIB_P, IbA_Cl7p (mmap-port): the P twin of             (       ), re-cut on the plain image's code: CODELENS's entry
   (           +0x54c: have = 0 to state + 140, strm spilled to FR + 0 at +0x5dc, into the loop's head +0x618), its end
   (+0x560: mode != BAD), and the tables after the loop (+0x56c: lens[256] = 0 is "invalid code -- missing
   end-of-block" at +0x880 through the message tail +0x124; else lencode = next = codes, lenbits = 9 and
   inflate_table(LENS, lens, nlen, &next, &lenbits, work) at +0x5a4 with s0 = &next and s8 = work kept for DISTS). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Tab4p IbA_Cl1p IbA_Cl2p.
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

(* a 2-byte cell read *)
Local Ltac read2 C :=
  unfold cell in C; eexists; split;
  [exact C | rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia].

(* the tables after the loop, inflate_table(LENS)'s return, inflate_table(DISTS)'s return *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x500 .. + 0x550,
   + 0x7f4 .. + 0x82c, + 0x83c, + 0x114): the tables start at + 0x7f4 and inflate_table(LENS) returns to + 0x82c
   (the carried + 0x56c / + 0x5a8 are inside the literal store and the decode); the entry spills s1 = OUT to
   16(sp) (1.3.1: strm to 0(sp)); the loop's end is `bne mode, BAD -> + 0x7f4`; the state is s3 (x19); the LENS
   call takes &next from s0 = state + 160 (the loop's invariant), &lenbits from 48(sp), work from 40(sp) into s9
   (x25; 1.3.1: s8) *)
Definition cl_T : Z := (addr! (AddrP.f_inflateBack + 0x7f4)).
Definition cl_LR : Z := (addr! (AddrP.f_inflateBack + 0x82c)).
Definition cl_DR : Z := (addr! (AddrP.f_inflateBack + 0x87c)).
Definition clH7_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x584))] [].
Definition clT_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x7f4))] [].
Definition clD7_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clIT7_C : cfg := CFG [] [] [] [AddrP.f_inflate_table] [].

(** CODELENS's entry: a2 = nlen, a0 = ndist, have = 0 to state + 156, out (s1) to FR + 16; into the loop
    (nlen + ndist > 0) *)
Lemma cl_entry : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP nl nd : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 9 = zw ZP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 ->
  257 <= nl <= 286 -> 1 <= nd <= 30 -> (S + 160 <= FR + 16 \/ FR + 24 <= S + 156) ->
  cell DPImg.psegs M (S + 148) 4 nl -> cell DPImg.psegs M (S + 152) 4 nd ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, FR + 16 <= bv_unsigned x < FR + 24 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw pcb_cl) M s6p_rom)
    (mkst R' (zw cl_H) (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 0)) (zw (FR + 16)) (Z_to_le_bytes 8 ZP)) s6p_rom)
    /\ getr R' 12 = zw nl /\ getr R' 10 = zw nd
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP nl nd H2 H26 H9 HFR HFRa HS HSa HZ Hnl Hnd D1 C132 C136 W140 WF.
  unfold pcb_cl, cl_H. symex_pc_lit.
  (* +0x55c compares ndist with negw(nlen) as 64-bit words *)
  assert (Neg : szwrap 32 (0 - nl) mod 2 ^ 64 = 2 ^ 64 - nl).
  { rewrite szwrap32_small by lia. rewrite <- (Z.mod_add (0 - nl) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia. }
  symex DPImg.psegs clH7_C 20%nat [true] [RVal (EVar 35%nat); RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (9, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 287); (36%nat, 31)]
    NoRegions [FR; S; ZP; nl; nd] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x500))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (rewrite Neg; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's end with mode != BAD: on to the tables *)
Lemma cl_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S md : Z),
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= md < 2 ^ 31 -> md <> BAD ->
  cell DPImg.psegs M (S + 8) 4 md -> cell DPImg.psegs M (FR + 96) 8 BAD ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_X) M s6p_rom) (mkst R' (zw cl_T) M s6p_rom)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S md H2 H26 HFR HFRa HS HSa Hmd Hnb C8 Cbad.
  unfold cl_X, cl_T. symex_pc_lit. unfold BAD in Hnb, Cbad.
  symex DPImg.psegs clT_C 10%nat [true] [RVal (EVar 34%nat); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31)]
    NoRegions [FR; S; md] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x514))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CX" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** lens[256] = 0: "invalid code -- missing end-of-block", mode = BAD, a0 = mode, to the dispatch *)
Lemma cl_tab_noeob : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (S + 680) 2 0 -> cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_T) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_7))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP H2 H26 H9 HFR HFRa HS HSa HZ HZa D1 D2 C664 Cbad WZ WM.
  unfold cl_T, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex DPImg.psegs clD7_C 20%nat [true] [RVal (ELit 0); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (27, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
    NoRegions [FR; S; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x7f4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (read2 C664).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** lens[256] != 0: lencode = next = codes, lenbits = 9; inflate_table(LENS, lens, nlen (a2, kept from the loop),
    &next, &lenbits, work), ra = cl_LR; s0 = &next and s9 = work for the DISTS call *)
Lemma cl_tab_lcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S e : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 8 = zw (S + 160) ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  (S + 7176 <= FR \/ FR + 240 <= S) -> 0 < e < 65536 ->
  cell DPImg.psegs M (S + 680) 2 e -> cell DPImg.psegs M (FR + 56) 8 (S + 1384) ->
  cell DPImg.psegs M (FR + 48) 8 (S + 136) ->
  cell DPImg.psegs M (FR + 40) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw cl_T) M s6p_rom)
    (mkst R' (zw AddrP.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 9))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6p_rom)
    /\ getr R' 10 = zw 1 /\ getr R' 11 = zw (S + 168) /\ getr R' 13 = zw (S + 160) /\ getr R' 14 = zw (S + 136)
    /\ getr R' 15 = zw (S + 808) /\ getr R' 8 = zw (S + 160) /\ getr R' 25 = zw (S + 808) /\ getr R' 1 = zw cl_LR
    /\ (forall q, reg_in q [1; 8; 10; 11; 13; 14; 15; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S e H2 H26 H23 H8 HFR HFRa HS HS2 HSa DfS He C664 C56 C40 C32 WS.
  unfold cl_T, cl_LR. symex_pc_lit.
  symex DPImg.psegs clIT7_C 30%nat [false]
    [RVal (EVar 34%nat); RVal (EAdd (EVar 33%nat) (ELit 1384));
     RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (8, EAdd (EVar 33%nat) (ELit 160))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 65536)]
    NoRegions [FR; S; e] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x7f4))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (read2 C664).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A0; rewrite A0; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A0; rewrite A0; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
