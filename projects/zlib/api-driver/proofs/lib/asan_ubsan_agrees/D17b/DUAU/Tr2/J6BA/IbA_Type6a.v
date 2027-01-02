(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (7 patches). type_pb_byte RE-WALKED on the both image (B:L123187 .. L123201): the both register file and the UBSan check x + 1 >= 2 (NEW premise 0 < x); RE-STATED. type_arm_C0 differs by left's cell 392 -> 376; its proof follows the both IBARM / IBVARS, type_nb_call through frames 456 / 448 and the plain refusal stub (IbIn6aW.ib_in_null_at with the NEW lemma type_rfn). The header's offsets are the template's and STALE. *)
(* ZIB_A, arm group Type (g-residue,           ): TYPE with last = 0, bits < 3, have = 0 on the dsl ASan image: the
   PULLBYTE after in() served (from +0x95c, type_pb_byte, the second half of IbA_Type2a.type_nb_byte) and the case where
   in() answers nothing (type_arm_C0, the twin of                            , through IbIn6a.ib_in_null_at).
   zlib 1.4 (unit-d           ): the PULLBYTE is + 0x960 .. + 0x998 and ends with `mv a2,s6` (put back in a2; s6 held
   it across in()); in() answering nothing goes to the stub + 0x2750 (IbIn6a.ib_in_null_at2). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6aW.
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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(** BOTH (b3): after in() served (have = n <> 0 in s8): one PULLBYTE from + 0xa20, as in IbA_Type2a.type_nb_byte past
    its bits and have tests: the UBSan check x + 1 >= 2 first (the NEW premise 0 < x) *)
Lemma type_pb_byte : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word)
    (NF x hold bits have b P L : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ 64 -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L -> 0 < x -> hold + b * 2 ^ bits < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Type2a.ty_pb) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Type1a.ty_sw) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R NF x hold bits have b P L H17 HSB H25 H21 H24 H28 HNF Hh Hb Hhv Hbb HP HL HPL Hx Hx0 Hov AmP AmN
    DPN Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in HSB. unfold ty_pb, ty_sw.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  assert (OR8 : Z.lor bits 8 = bits + 8).
  { destruct (Z.eq_dec bits 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec bits 1) as [->|]; [reflexivity|].
    replace bits with 2 by lia. reflexivity. }
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  - symexF s6a_segs ityS_C 30%nat [true; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
      [(17, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (24, EVar 35%nat);
       (28, ELit 2)]
      [(32%nat, 2^48); (33%nat, 2^64); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
      NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xa20))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PB0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-PB0" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by lia; lia
                                                             | match goal with |- ?G => idtac "G25" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G21" G end; fail]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF s6a_segs ityS_C 30%nat [true; false; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(17, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (24, EVar 35%nat);
       (28, ELit 2)]
      [(32%nat, 2^48); (33%nat, 2^64); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
      NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xa20))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PB1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-PB1" T end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by lia; lia
                                                             | match goal with |- ?G => idtac "G25b" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G21b" G end; fail]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
Qed.

Lemma ret_inret : ret_ok (zw ty_inret).
Proof. unfold ty_inret, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Section TypeC0.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (* BOTH (b3), NEW: TYPE's return leg when in() answered nothing (IbA_Type2a.type_inret_null: a7 reloaded from
     frame 472, t3 = 2, to the plain refusal stub + 0x2900), in the form IbIn6aW.ib_in_null_at takes *)
  Lemma type_rfn : forall (M0 : word -> option byte) (R0 : bvmap 5 word), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M0 (FA + 472) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) ->
    exists R0', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Type2a.ty_inret) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32)
                /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q).
  Proof using C FP.
    intros M0 R0 H10 H9 C472.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    destruct (type_inret_null RNG M0 R0 FA (bc_NF v) H9 H10 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
      as (R0' & MS0 & R17 & _ & FR0).
    exists R0'. split; [exact MS0|]. split; [exact R17 | exact FR0].
  Qed.

  (** last = 0, bits < 3, have = 0, in() answers nothing: the head, the call, in_fail, inf_leave with Z_BUF_ERROR *)
  Lemma type_arm_C0 : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 376) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> ir_have (w_r (b_w b)) = 0 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_leave.
  Proof.
    intros b I0 R M HM HA HV CL Hm Hl Hb Hh0 Hlf Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (HF & A27 & A19 & A12 & A10 & A18 & A17 & A28).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    rewrite Hh0 in V24.
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    pose proof (bm_last _ _ _ _ HM) as Cl. rewrite Hl in Cl.
    destruct (type_pre0 RNG M R FA S F9
                ltac:(lia) ltac:(lia) ltac:(tj_fs) Sh12 ltac:(tj_fs) Cl
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & FR1).
    (* BOTH (b3): in() through frame 448, in_desc from frame 456, the address of next from a7 *)
    destruct (type_nb_call RNG M R1 FA (bc_NF v) (bc_CP v) (ir_bits (w_r (b_w b)))
                ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite FR1 by reflexivity; exact A17)
                ltac:(rewrite FR1 by reflexivity; exact V21) ltac:(rewrite FR1 by reflexivity; exact V24)
                ltac:(rewrite FR1 by reflexivity; exact A28)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(tj_fs) ltac:(tj_fs)
                (fp_frame472 v RNG FP C))
      as (R2 & MS2 & R2_10 & R2_11 & R2_1 & FR2).
    destruct b as [w i o]. cbn [b_w b_i b_o] in *.
    destruct (IbIn6aW.ib_in_null_at v C RNG FP ty_inret (mkB w i o) w I0 R2 M ret_inret
                type_rfn HM
                ltac:(unfold IBFIX; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; repeat split; assumption)
                Hh0 CL
                R2_10 R2_11 R2_1 Hn Hz)
      as (R' & M' & MS3 & MF & HM' & HF' & HVL & CL' & R22 & R19).
    exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
    rewrite (back_step_type_null (mkB w i o) Hm (back_type_am_leave w Hl Hb Hh0) Hn).
    cbn [b_w b_i b_o]. rewrite (ib_in_fst_nil i Hn).
    unfold ib_arm_post.
    split; [exact MF|]. split; [reflexivity|].
    split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w) Z_BUF_ERROR) i o)))); rewrite bput_id; exact HM'|].
    split; [exact HF'|]. split; [exact HVL|]. split; [exact CL'|]. split; [exact R22 | exact R19].
  Qed.
End TypeC0.
End FXG.
