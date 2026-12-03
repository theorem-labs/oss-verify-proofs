(*                      (                               ,                 ; P2,                   ): D17b/DUAU/Tr2/J6BA/
   IbA_DistExt1b.v, the AU re-proof of the replay-REFUSED Both text of that name (never opened). DERIVED from the readable,
   guard-clean AU port of Both J6BA/IbA_LenExt1b (         's P1, md5                                 ) by                      in the AU (= 11-15 Both,
                                                        ) inflateBack the distance code's NEEDBITS(extra) loop + 0x20d8 ..
   + 0x2164 is the length code's loop + 0x1b50 .. + 0x1bdc instruction for instruction, shifted by 0x588 (the same registers,
   frame slots 264 / 104 and state->extra at S + 116); both exits run `li a0,31; bltu` to the D point. So lx_* -> dx_*,
   IbA_LenExt1a -> IbA_DistExt1a (dx_H + 0x20d8, dx_D + 0x21c0), offsets + 0x588. Statement shapes checked against the readable
   Both users IbA_DistExt2a (dx_have / dx_call / dx_pull / dxp_mem / dx_R) and IbA_DistExt3a (dx_ret_null / dx_R / dx_R_ret).
   ALL COMMENTS BELOW ARE THE SOURCE'S, UNCHANGED: they describe the LENGTH loop (lx_*, + 0x1b50 ..) and its provenance,
   not this text; only the code was renamed / shifted, and its 5 `AddrAU.` qualifiers were written as the full path
   (              ,                   ). ONE STATEMENT CHANGE against the source, by the user check: dx_ret_null takes
   x9 = FA BEFORE x10 = 0 (the order of its readable user IbA_DistExt3a's call, l.123, and of IbA_DistSym2b's
   ds_ret2_null; the length source's lx_ret_null has x10 first); intros swapped with it, proof unchanged.       dx_pull's
   PROOF is re-split (                     four bullets, each walk OPENED with the ASan r2 twins' symexF_open kit and its
   side goals closed one per sentence; the source ran the four walks in one 31.7 s sentence). USER CHECK:
            's AU P1 IbA_DistExt1a 1f6a275a (the dependency), IbA_DistExt2a fd6de7b5 and IbA_DistExt3a 5905d0fb (the
   users) build unchanged over this text and IbA_DistSym2a fc8de0d9. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                     (ASan text md5         , first 8), NEEDBITS(extra) for a length code's extra bits, RE-WALKED on the both inflateBack (both listing L124287 .. L124326, + 0x1b50 .. + 0x1bec, and the loop's exit L124404 .. L124405, + 0x1d24 .. + 0x1d28). BARE heads. EVERY STATEMENT IS RE-STATED (rows:                          , section 2). What differs from the ASan text: (1) the code points: lx_H = + 0x1b50 and lx_D = + 0x1d2c (                      ), lx_R = + 0x1b64, lx_P = + 0x1b74; (2) have is s8 (x24), next's address a7 (x17), hold s9 (x25), bits s5 (x21) AND its copy s2 (x18: the shift count), the shadow base s7 (x23); (3) the call is `ld a0,456(s1) ; mv a1,a7 ; ld a2,448(s1) ; jalr a2`; in()'s return leg sets t3 := 2 and reloads a7 from frame 472 (as LEN's other loops: the shapes of                       ); the in() failure stub is b3's + 0x2900; (4) the pull: UBSan checks next + 1 against t3 (so 0 < nx is a premise) and the shift count (bits <= 63); &extra's shadow address is read from the FRAME CELL 264 (                                stored it) and &extra from frame 104; the store of next + 1 comes BEFORE the byte's shadow check; extra is re-read into a1 (x11); on the way to lx_D one more UBSan check, extra <= 31 (+ 0x1d24). Other comments are the ASan text's and may name ASan numbers. *)
(* ZIB_A, arm group LEN (g-residue,           ): NEEDBITS(extra) for a length code's extra bits on the dsl ASan image
   (part of the ASan twin of                's dist_arm), in the footprint form:
   - lx_have: from the loop head lx_H with have != 0 to the pull lx_P;
   - lx_call: have = 0: in(in_desc, &next), ra = lx_R;
   - lx_ret_ok / lx_ret_null: from lx_R: on to lx_P when in() served, else to the in() failure stub;
   - lx_pull: from lx_P one byte off next (its shadow: 0, or a partial granule the byte lies in), &extra's shadow
     checked, hold += byte << bits, bits + 8, have - 1, a1 = extra; bits >= extra goes to IbA_LenExt1a.lx_D, else
     back to lx_H. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6aW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistExt1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2, H3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P3 |- _ =>
            let A := fresh in let B := fresh in let C := fresh in
            assert (A : P1) by exact H1; assert (B : P2) by exact H2; assert (C : P3) by exact H3; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac idx :=
  try match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL _ _ = _ |- _ => rewrite !H end;
  try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite !H end;
  rewrite ?Z.mod_small by lia.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [ reflexivity
        | idx; f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by nia; lia
        | match goal with |- ?G => idtac "REGV" r G end; fail ].
(* the side goals of one trip, in this order *)
Local Ltac trip_side Rk :=
  try exact Rk;
  try idx;
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd);
  try sh_rd;
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_sep);
  try sh_sep;
  try sh_sep1;
  try side;
  try (idx; symexF_acc);
  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

Definition dx_P : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20fc)).   (* the pull: `ld a0,0(a7)` *)
Definition dx_R : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20ec)).   (* in()'s return: `li t3,2` *)
Definition dxP_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [dx_P] [].
Definition dxI_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in] [].
Definition dxN_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull] [].
Definition dxL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dx_D; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dx_H] [].

Lemma dx_R_ret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

(** have != 0: to the pull. b2, both image: `bnez s8, + 0x1b74` (L124287) *)
Lemma dx_have : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> 0 < have < 2 ^ 31 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dx_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R have H24 Hhv. unfold dx_H, dx_P. symex_pc_lit.
  symexF s6a_segs dxP_C 5%nat [true] (@nil (option expr)) [(24, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20d8))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XV" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

(** have = 0: in(in_desc, &next). b2, both image: L124288 .. L124291 *)
Lemma dx_call : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 456) 8 CP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 448) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dx_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_R
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA NF CP H9 H24 H17 HFA HNF HC C456 C448 Rf. unfold dx_H. symex_pc_lit.
  symexF s6a_segs dxI_C 10%nat [false] [RVal (EVar 35%nat); RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in)]
    [(9, EVar 32%nat); (24, ELit 0); (17, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (35%nat, 2^63)]
    NoRegions [FA; NF + 32; 0; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20d8))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XC" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold dx_R; reflexivity| fr_done Hfr].
Qed.

(** in() answered n != 0: have = n, to the pull. b2, both image: `li t3,2 ; ld a7,472(s1) ; mv s8,a0 ; beqz a0`
    (L124292 .. L124295), not taken *)
Lemma dx_ret_ok : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF n : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> 0 < n < 2 ^ 31 -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA NF n H10 H9 Hn HFA HNF C472 Rf. unfold dx_R, dx_P. symex_pc_lit.
  symexF s6a_segs dxP_C 8%nat [false] [RVal (EVar 34%nat)] [(10, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^59); (34%nat, 2^48)]
    NoRegions [n; FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20ec))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XO" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

(** in() answered 0: to the failure stub (the shape IbIn6aW.ib_in_null_at takes for its return) *)
Lemma dx_ret_null : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA NF H9 H10 HFA HNF C472 Rf.
  unfold dx_R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull. symex_pc_lit.
  symexF s6a_segs dxN_C 8%nat [true] [RVal (EVar 33%nat)] [(10, ELit 0); (9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^48)]
    NoRegions [FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20ec))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: try symexF_acc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XN" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S e hold bits have nx byte P L : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32).
  (* b2, both image: t3 = 2, the bound of the UBSan check of next + 1 *)
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits < e.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  (* b2, both image: the UBSan check `bgeu next + 1, 2`: next is not null *)
  Hypothesis Hx0 : 0 < nx.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M nx 1 byte.
  (* b2, both image: &extra's shadow address from the frame cell 264, &extra from frame 104 *)
  Hypothesis C264 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 ((S + 116) / 2 ^ 3 + 2147450880).
  Hypothesis C104 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 104) 8 (S + 116).
  Hypothesis C100 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 116) 4 e.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8.
  Hypothesis Rp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis Rpsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Definition dxp_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  (* THE RUN (L124296 .. L124326, L124404 .. L124405): ld a0,0(a7) [nx]; add a1,a0,1; bltu a1,t3 (not taken);
     sd a1,0(a7); li a1,63; bltu a1,s2 (not taken); the byte's shadow [k] (k <> 0: taken to + 0x1bd0: and a2,a0,7;
     blt a2,a1 (taken) back to + 0x1b9c); ld a1,264(s1) [&extra's shadow address]; lb [0]; lbu a0,0(a0) [byte];
     bnez a1 (not taken); sll a0,a0,s2; ld a1,104(s1) [&extra]; lwu a1,0(a1) [e]; add s9,a0,s9; addw s8,s8,-1;
     add s2,s2,8; add s5,s5,8; bltu s2,a1 (bits + 8 < e: taken, to + 0x1b50); else j + 0x1d24: li a0,31;
     bltu a0,a1 (not taken), on to + 0x1d2c *)
  (*      (         ): the walk OPENED (symexF with its six side assertions left open, the ASan r2 twins' symexF_open
     kit as in my IbA_DistSym2a), the side goals closed one per sentence by sdx *)
  (* the A08 speed kit (            ): symexF_acc tries only the rng fact whose base occurs in the address *)
  Local Ltac symexF_acc_hook0 ::=
    lazymatch goal with
    | |- acc_in _ (zw (shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
    | |- acc_in _ (zw ?E, _) =>
        lazymatch E with
        | context [zaluw] => idtac
        | ?X / 2 ^ 3 + ?c =>
            lazymatch goal with
            | |- acc_in ?RNG (_, ?n) =>
                match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    lazymatch X with context [P] => idtac end;
                    apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                      [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
                end
            end
        | _ =>
            lazymatch goal with
            | |- acc_in ?RNG (_, ?n) =>
                match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch E with context [lo] => idtac end;
                    apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
                end
            end
        end
    end.
  Local Ltac symexF_acc_hook ::=
    lazymatch goal with
    | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
              [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
        end
    | |- acc_in ?RNG (zw ?E, ?n) =>
        match goal with
        | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
        end
    end.
  Local Ltac sfo_sc0 := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
  Local Ltac sfo_pins0 := cbn [pins_ok];
    repeat match goal with
           | |- context [reg_of_nat (Z.to_nat ?z)] =>
               let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
               change (reg_of_nat (Z.to_nat z)) with n
           end;
    symex_cbn;
    repeat match goal with |- _ /\ _ => split end; try exact I.
  Local Ltac sfo_vb0 := cbn [vb_goals]; symex_cbn;
    repeat match goal with |- _ /\ _ => split end; try exact I.
  Local Ltac sfo_fb0 := cbn [fb_goals]; symex_cbn;
    repeat match goal with |- _ /\ _ => split end; try exact I;
    try (intros; symex_cbn; solve [auto | split; auto | lia]).
  Local Ltac sfo_sok0 := cbn [rg_goals];
    repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
    unfold rg_goal; cbn [fst snd]; symex_cbn;
    repeat match goal with
           | |- context [Z.to_nat ?e] =>
               let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
           end;
    try (split; [lia|]); try (split; [lia|]).
  Local Ltac sfo_acc0 := unfold accs_ok;
    repeat first [ apply Forall_nil | apply Forall_cons ];
    cbv beta iota; symex_cbn.
  Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
    symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
    symex_closed decl;
    lazymatch ms with
    | mkst ?regs ?pcw ?mem ?rom =>
      let pcz := lazymatch pcw with
                 | zw ?z => z | Z_to_bv 64 ?z => z
                 | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
      let nv := symex_len pvals in
      let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
      let ss0 := constr:(entry_state pcz pins vbx nv sok) in
      let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
      let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
      lazymatch res with
      | (?ss1, ?scs) =>
        let scsr := eval vm_compute in (rev scs) in
        let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
        let Hsc := fresh "Hsc" in
        let Hpins := fresh "Hpins" in
        let Hvb := fresh "Hvb" in
        let Hfb := fresh "Hfb" in
        let Hsok := fresh "Hsok" in
        let Hacc := fresh "Hacc" in
        let Hinv := fresh "Hinv" in
        assert (Hsc : scs_denot segs mem EE scsr);
        [ idtac
        | let Hsc0 := fresh "Hsc0" in
          assert (Hsc0 : scs_denot segs mem EE scs)
            by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
          clear Hsc; rename Hsc0 into Hsc;
          assert (Hpins : pins_ok EE regs pins);
          [ idtac
          | assert (Hvb : vb_goals EE vbx);
            [ idtac
            | let fbv := eval vm_compute in (c_fb C) in
              assert (Hfb : fb_goals EE fbv);
              [ idtac
              | assert (Hsok : rg_goals segs mem EE sok);
                [ idtac
                | assert (Hacc : accs_ok RNG EE accs);
                  [ idtac
                  | let Haccs := fresh "Haccs" in
                    assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                    = accs) by (vm_compute; reflexivity);
                    destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                              ss1 scs RNG
                              ltac:(vm_compute; reflexivity)
                              ltac:(reflexivity)
                              ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                              Hsc Hpins Hvb Hfb Hsok
                              ltac:(rewrite Haccs; exact Hacc))
                    as (R & HR & Hfr & Hinv & Hms);
                  clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                  let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                  change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                  cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                  symex_cbn_in Hms; symex_pc_lit_in Hms
                ] ] ] ] ] ]
      end
    end.
  Local Ltac sdx Rk :=
    lazymatch goal with
    | |- @ex (bvmap _ _) _ => idtac
    | |- acc_in _ _ => first [ solve [symexF_acc] | solve [idx; symexF_acc] | solve [trip_side Rk]
                           | match goal with |- ?G => idtac "SDLEFT" G end; fail ]
    | |- ?G0 => first [ exact Rk | solve [symex_auto] | solve [trip_side Rk] | solve [symex_auto; trip_side Rk]
                     | idtac "SDLEFT" G0; fail ]
    end.
  Local Tactic Notation "walk" constr(D) constr(kr) constr(vals) ident(R') ident(HR) ident(Hfr) ident(Hms) :=
    symexF_open s6a_segs dxL_C 50%nat D
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); kr; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat);
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat)]
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat);
       (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2)]
      [(32%nat, 2^59); (33%nat, 2^15); (34%nat, 15); (35%nat, 2^31); (36%nat, 2^48); (37%nat, 2^47); (38%nat, 256);
       (39%nat, 2^60); (40%nat, 2^60); (41%nat, 16); (42%nat, 8)]
      NoRegions vals NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x20fc))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Lemma dx_pull :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dx_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if e <=? bits + 8 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dx_D else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistExt1a.dx_H)) dxp_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + byte * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw e
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    assert (P15 : 2 ^ bits <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
    assert (B100 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in H23, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DNF.
    unfold dx_P, dxp_mem, dx_D, dx_H.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z_le_gt_dec e (bits + 8)) as [Le | Gt].
    - rewrite (proj2 (Z.leb_le e (bits + 8)) Le). cbv iota. symex_pc_lit.
      destruct (Z.eq_dec k 0) as [-> | Hk0].
      + walk ([false; false; false; false; false; false]) (RVal (ELit 0)) ([FA; hold; bits; have; NF + 32; nx; byte; (S + 116) / 2 ^ 3 + 2147450880; S + 116; e; 0]) R' HR Hfr Hms.
        6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-XP0D" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (18%bv : reg)|].
        split; [regv HR (24%bv : reg)|]. split; [regv HR (11%bv : reg)|].
        fr_done Hfr.
      + pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
        walk ([false; false; true; true; false; false; false]) (RVal (EVar 42%nat)) ([FA; hold; bits; have; NF + 32; nx; byte; (S + 116) / 2 ^ 3 + 2147450880; S + 116; e; k]) R' HR Hfr Hms.
        6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-XPKD" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (18%bv : reg)|].
        split; [regv HR (24%bv : reg)|]. split; [regv HR (11%bv : reg)|].
        fr_done Hfr.
    - rewrite (proj2 (Z.leb_gt e (bits + 8)) ltac:(lia)). cbv iota. symex_pc_lit.
      destruct (Z.eq_dec k 0) as [-> | Hk0].
      + walk ([false; false; false; false; true]) (RVal (ELit 0)) ([FA; hold; bits; have; NF + 32; nx; byte; (S + 116) / 2 ^ 3 + 2147450880; S + 116; e; 0]) R' HR Hfr Hms.
        6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-XP0H" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (18%bv : reg)|].
        split; [regv HR (24%bv : reg)|]. split; [regv HR (11%bv : reg)|].
        fr_done Hfr.
      + pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
        walk ([false; false; true; true; false; true]) (RVal (EVar 42%nat)) ([FA; hold; bits; have; NF + 32; nx; byte; (S + 116) / 2 ^ 3 + 2147450880; S + 116; e; k]) R' HR Hfr Hms.
        6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk. 1: sdx Rk.
        all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-XPKH" G end.
        exists R'. split; [hms Hms|].
        split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (18%bv : reg)|].
        split; [regv HR (24%bv : reg)|]. split; [regv HR (11%bv : reg)|].
        fr_done Hfr.
  Qed.
End Pull.
End FXG.
