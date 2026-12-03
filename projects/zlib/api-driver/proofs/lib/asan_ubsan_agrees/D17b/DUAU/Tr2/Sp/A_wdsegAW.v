(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (                ), seat of             ,             the WALK part of the both twin of                  
   (template md5         ) under the split by name: want_def RE-WALKED on the both listing (       , 576 bytes, 144
   instructions; 141 of them are walked here: not the UBSan trap at + 0x234 and the two instructions of the report
   call), in the footprint form (evtF over RNG), cut at want_def's calls; the model is b6's laid A_wantinfWA.v
   (want_inf has the same new shape). The non-walk part (addresses, frame, wbA, the byte arithmetic) is A_wdsegA.v.
   Inside want_def on the both image: s0 = hn, s1 = the stream, s2 = V, s3 = wb, s4 = level, s5 = ml, s6 = st,
   s7 = rc, s8 = SHB (read through the .got slot); the 96-byte frame at SP - 96 holds n at +8 and the ten saves.
   wdA_w1   entry: the prologue ; n = 0 ; dsl_hget(V, K_DEF, &n)                       (the template's statement)
   wdA_w2   back from dsl_hget (a0 = the stream or 0): 0 -> the create path | s1 = it ; hn == 0 -> the return |
            the UBSan alignment test of hn ; *hn = n (its shadow check) ; the return     (one premise more: hn mod 8 = 0)
   wdA_ret  + 0x1dc: a0 = s1 ; the ten restores ; ret                                   (the template's statement)
   wdA_w3   the create path: new_stream(V)                                              (ASan: dsl_zalloc(V, 112))
   wdA_r0   + 0x1d8: s1 = 0 ; the return
   wdA_w4   back from new_stream (a0 = zs): 0 -> + 0x1d8 | s1 = zs ; the first dsl_u8(V) (ASan: the three hook stores)
   wdA_u1   back from the first dsl_u8 (a0 = b): s4 = b % 11 ; the second dsl_u8(V)     (ASan: the inlined reads)
   wdA_u2   back from the second: s3 = b & 7 ; the third dsl_u8(V)
   wdA_u3   back from the third: wrap = b % 3 (a mulhu with the rodata constant at        ) ; s3 = wb from bs and
            wrap ; s4 = level - 1 ; the fourth dsl_u8(V)
   wdA_u4   back from the fourth: s5 = b % 9 + 1 ; the fifth dsl_u8(V)
   wdA_u5   back from the fifth: s6 = b % 5 ; + 0x184
   wdA_c1   + 0x184: deflateInit2_(s1, s4, 8, s3, s5, s6, the version string, 112)
   wdA_c2   back from deflateInit2_ (a0 = rc): s7 = rc ; dsl_note(V, fmt, s4, s3, s5, s6, s7)
   wdA_c3   back from dsl_note: s7 == 0 -> s3 = s3 + 64 ; dsl_hput(V, K_DEF, s1, s3) | + 0x1d8
   wdA_c4   back from dsl_hput: hn == 0 -> the return | the alignment test ; the shadow check of *hn ; *hn = s3 ;
            the return                                                                   (one premise more: hn mod 8 = 0)
   The reads of the five choice bytes are dsl_u8's contract (seat s5's dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof): the consumer applies it
   between these lemmas, as b6's wi_choiceA does. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
(* r2 AU (                  ): A7_segA / A8_segA are NO AU TWIN (walks inside the out-of-line dsl_step); the three
   image-free items this text took from them are restated below under their 11-15 names (   ): shr3_leA, sh1 (A7_segA),
   shk (A8_segA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(**     restatements (11-15 D17b/Both/DUA/Sp/A7_segA.v l.83 / l.97 and A8_segA.v l.114, image-free, same names and texts) *)
Lemma shr3_leA : forall x, 0 <= x -> 0 <= Z.shiftr x 3 /\ 8 * Z.shiftr x 3 <= x.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
  apply Z.mul_div_le. lia.
Qed.
(* a read fact for a one-byte shadow cell (the u8ro form of ShadowA) *)
Ltac sh1 H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m A [b] 0 b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.
(* a shadow check's bnez on a literal 0 byte (lb or lbu): not taken *)
Ltac shk :=
  first [ if_false
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF ?s ?r ?q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF s r q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R Fr b x y z w)) end
        | idtac ].

(* a branch whose condition computes: the side it computes to (zstep may already have taken it) *)
Local Ltac wd_brlit :=
  try (lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF ?s ?r ?q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
         first [ change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF s r q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R Fr a x y z w)) | change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF s r q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R Fr b x y z w)) ] end).
Local Ltac wd_t := first [ (let G := fresh "G" in brF_t G; try clear G) | wd_brlit ].
Local Ltac wd_f := first [ (let G := fresh "G" in brF_f G; try clear G) | wd_brlit ].

(* the continuation K holds the register value v; K' takes ANY word equal to v in its place (the walk's register file
   is a tree after the steps, so the value the code computed is taken by unification and the equation is left) *)
Local Ltac wd_gen K v K' :=
  let T := type of K in
  let T' := eval pattern v in T in
  lazymatch T' with
  | ?P _ => assert (K' : forall w : word, w = v -> P w) by (intros ? ->; exact K); cbv beta in K'
  end.
(* Z_to_bv 64 (an expression of the byte b alone) = Z_to_bv 64 (another one): the check over the 256 bytes *)
Local Ltac wd_byte_eq b BR :=
  lazymatch goal with
  | |- Z_to_bv 64 ?e = Z_to_bv 64 ?t =>
      let g := eval pattern b in e in
      let h := eval pattern b in t in
      lazymatch g with
      | ?gg _ => lazymatch h with
                 | ?hh _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wdA_byte_wz gg hh ltac:(vm_compute; reflexivity) b BR)
                 end
      end
  end.

(* the two register equations of wdA_u3's join *)
Local Ltac wd_wb_eq bs :=
  first [ reflexivity
        | (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge.Z_to_bv_eqm; reflexivity)
        | (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wbA_nz bs _) by lia; cbn [Z.eqb Pos.eqb]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge.Z_to_bv_eqm; Z.div_mod_to_equations; lia) ].
Local Ltac wd_lv_eq :=
  first [ reflexivity | (apply f_equal; lia) | (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge.Z_to_bv_eqm; Z.div_mod_to_equations; lia) ].

Section Seg.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA : Z).

  (** [wdA_w1]: addi sp,sp,-96 ; the ten saves ; s0 = hn ; s2 = V ; s8 = SHB (auipc ; ld .got ; ld) ; n = 0 ;
      dsl_hget(V, K_DEF, &n) *)
  Lemma wdA_w1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (hn : Z) (j0 j8 jsv : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP + -96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 80 jsv] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP + -96) 96 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    (forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP + -96, SP)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP + -96) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j0 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) ->
       forall y10 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HGET) (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz 3)
                                 (wz (SP + -88)) x13 x14 x15 x16 x17 (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27
                                 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hget) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz hn) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros S0 SH MI SHB0 FR RF RIMG K. unfold A_WD, A_WD_RET_HGET, wd_frameA in *.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* addi sp ; 10 saves ; mv s0,a1 ; mv s2,a0 ; auipc ; ld .got ; ld SHB ; sd zero,8(sp) ; li a1,3 ; addi a2,sp,8 ;
       mv a0,s2 ; jal dsl_hget *)
    do 21 zstep.
    eapply K; try eassumption. split; eassumption.
  Qed.

  (** [wdA_w2]: back from dsl_hget (a0 = e): e == 0 -> the create path | s1 = e ; hn == 0 -> the return |
      the UBSan alignment test of hn ; s3 = n ; the shadow check of *hn ; *hn = n ; the return *)
  Lemma wdA_w2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (e hn n : Z) (hv : word)
      (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= e < 2 ^ 64 -> 2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 -> 0 <= n < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP + -88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP + -96) 96 ->
    (e <> 0 -> hn <> 0 -> SP <= hn /\ hn + 8 <= 2 ^ 47 /\ hn mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hv]
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [Z_to_bv 8 0] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) 1
                /\ Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 1 <= SP - 96) ->
    (e = 0 -> forall y10 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_CREATE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (e <> 0 -> hn = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz e) (wz e) x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (e <> 0 -> hn <> 0 -> forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hn, hn + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP + -88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] -> forall y10 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz e) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz n) x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz e) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HGET)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros ER S0 SH NR MI CN RF HNF KC KR KS. unfold A_WD_RET_HGET, A_WD_CREATE, A_WD_RET in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x54))) by (cbn; lia).
    (* beqz a0 *)
    zstep. destruct (Z.eq_dec e 0) as [E0|E1].
    - subst e. brF_t G0. try clear G0. apply KC. reflexivity.
    - brF_f G0. try clear G0.
      (* mv s1,a0 ; beqz s0 *)
      zstep. zstep. destruct (Z.eq_dec hn 0) as [H0|H1].
      + subst hn. brF_t G1. try clear G1. apply KR; [exact E1| reflexivity].
      + destruct (HNF E1 H1) as (HL & HH & H8 & CH & SHH & RH & RSH & SEP).
        brF_f G1. try clear G1.
        pose proof (land7_mod8 hn ltac:(lia) H8) as L7.
        pose proof (shr3_leA hn ltac:(lia)) as Q0.
        pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
        (* and a0,s0,7 ; bnez a0 (not taken: hn is 8-aligned) *)
        zstep. zstep. brF_f G2. try clear G2.
        sh1 SHH.
        (* ld s3,8(sp) ; srl ; add ; lbu shadow(hn) ; bnez ; sd s3,0(s0) ; j *)
        zstep. zstep. zstep. zstep. zstep. shk. zstep. zstep.
        eapply KS; eassumption.
  Qed.

  (** [wdA_ret] + 0x1dc: a0 = s1 ; the ten restores ; addi sp,sp,96 ; ret *)
  Lemma wdA_ret : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (j0 : list byte)
      (nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 : word)
      (y1 x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17 y18 y19 y20 y21 y22 y23 y24 x25 x26 x27 x28 x29 x30 x31 : word),
    2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP + -96) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j0 nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP + -96) 96 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 y9 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
                              y18 y19 y20 y21 y22 y23 y24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros S0 SH FR RF K. unfold A_WD_RET, wd_frameA in *.
    (* mv a0,s1 ; 10 loads ; addi sp,sp,96 ; ret *)
    do 13 zstep.
    replace (SP + -96 + 96) with SP by lia.
    exact K.
  Qed.

  (** [wdA_w3] the create path: new_stream(V) *)
  Lemma wdA_w3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (hn : Z)
      (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NEW) (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) x11 x12 x13 x14 x15
                              x16 x17 (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_new_stream) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_CREATE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof. intros until x31. intros K. unfold A_WD_CREATE, A_WD_RET_NEW in *. zstep. zstep. exact K. Qed.

  (** [wdA_r0] + 0x1d8: s1 = 0 ; the return *)
  Lemma wdA_r0 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_NONE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof. intros until x31. intros K. unfold A_WD_NONE, A_WD_RET in *. zstep. exact K. Qed.

  (** [wdA_w4]: back from new_stream (a0 = zs): zs == 0 -> + 0x1d8 | s1 = zs ; the first dsl_u8(V) *)
  Lemma wdA_w4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (zs : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= zs < 2 ^ 64 ->
    (zs = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz zs) x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_NONE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (zs <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U1) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz vA) x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz zs) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NEW)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros ZR K0 K1. unfold A_WD_RET_NEW, A_WD_NONE, A_WD_RET_U1 in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x8c))) by (cbn; lia).
    (* beqz a0 *)
    zstep. destruct (Z.eq_dec zs 0) as [Z0|Z1].
    - subst zs. brF_t G0. try clear G0. exact (K0 eq_refl).
    - brF_f G0. try clear G0.
      (* mv s1,a0 ; mv a0,s2 ; jal dsl_u8 *)
      zstep. zstep. zstep. exact (K1 Z1).
  Qed.

  (** [wdA_u1]: back from the first dsl_u8 (a0 = the byte b): s4 = b % 11 (the level, before its - 1) ; the second
      dsl_u8(V) *)
  Lemma wdA_u1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall y11 y12 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U2) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 x13 x14 x15 x16 x17
                                 (wz vA) x19 (wz (b mod 11)) x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U1)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros BR K. unfold A_WD_RET_U1, A_WD_RET_U2 in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x9c))) by (cbn; lia).
    (* zext.b a1,a0 ; li a2,117 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 3 ; li a2,11 ; mul ; subw ;
       zext.b s4,a0 ; mv a0,s2 ; jal dsl_u8: clang's b % 11 *)
    do 15 zstep.
    wd_gen K (wz (b mod 11)) K'. eapply K'. wd_byte_eq b BR.
  Qed.

  (** [wdA_u2]: back from the second dsl_u8 (a0 = b): s3 = b & 7 (the window base's choice) ; the third dsl_u8(V) *)
  Lemma wdA_u2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U3) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz (b mod 8)) x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U2)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros BR K. unfold A_WD_RET_U2, A_WD_RET_U3 in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0xd8))) by (cbn; lia).
    (* and s3,a0,7 ; mv a0,s2 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    rewrite (wdA_land7 b) by lia. exact K.
  Qed.

  (** [wdA_u3]: back from the third dsl_u8 (a0 = b), s3 = bs, s4 = the level before its - 1: wrap = b % 3 (a mulhu
      with the rodata constant at        ) ; s3 = wb from bs and wrap ; s4 = level - 1 ; the fourth dsl_u8(V) *)
  Lemma wdA_u3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b bs lvr : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 0 <= bs < 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    (forall y11 y12 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U4) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 x13 x14 x15 x16 x17
                                 (wz vA) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wbA bs (b mod 3))) (wz (lvr - 1)) x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz bs) (wz lvr) x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U3)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros BR BSR MI RIMG K. unfold A_WD_RET_U3, A_WD_RET_U4 in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0xe4))) by (cbn; lia).
    pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as WR.
    remember (b mod 3) as w eqn:EW in *.
    (* the join at + 0x130: mv a0,s2 ; jal dsl_u8 *)
    assert (KK : forall (w10 w11 w12 w19 w20 : word), w19 = wz (wbA bs w) -> w20 = wz (lvr - 1) ->
        evtF psegs RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 w10 w11 w12 x13 x14 x15 x16 x17
                                  (wz vA) w19 w20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                             F (wz (addr! (AddrAU.f_want_def + 0x130))) fc None m (seg_rom psegs))).
    { intros w10 w11 w12 w19 w20 -> ->. zstep. zstep. eapply K. }
    clear K.
    (* the wrap choice in a0, at + 0x100: beqz s3 *)
    assert (KW : forall (w10 w11 w12 : word), w10 = wz w ->
        evtF psegs RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 w10 w11 w12 x13 x14 x15 x16 x17
                                  (wz vA) (wz bs) (wz lvr) x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                             F (wz (addr! (AddrAU.f_want_def + 0x100))) fc None m (seg_rom psegs))).
    2: { (* auipc ; ld a1 (the rodata constant) ; zext.b a0 ; mulhu ; sll ; sub ; sub: clang's b % 3 *)
         do 7 zstep. eapply KW. rewrite EW. wd_byte_eq b BR. }
    clear EW. intros w10 w11 w12 ->.
    assert (W3 : w = 0 \/ w = 1 \/ w = 2) by lia. clear WR.
    destruct (Z.eq_dec bs 0) as [B0|B1]; [subst bs|]; destruct W3 as [W|[W|W]]; subst w.
    - (* bs = 0, wrap 0: beqz s3 (taken) ; seqz ; xor s3,a1,9 ; add s4,-1 ; beqz a0 (taken) *)
      zstep. wd_t. zstep. zstep. zstep. zstep. wd_t.
      eapply KK; [wd_wb_eq 0| wd_lv_eq].
    - (* bs = 0, wrap 1: .. ; beqz a0 (not taken) ; li a1,1 ; bne (not taken) ; neg s3 ; j *)
      zstep. wd_t. zstep. zstep. zstep. zstep. wd_f. zstep. zstep. wd_f. zstep. zstep.
      eapply KK; [wd_wb_eq 0| wd_lv_eq].
    - (* bs = 0, wrap 2: .. ; bne (taken) ; add s3,16 *)
      zstep. wd_t. zstep. zstep. zstep. zstep. wd_f. zstep. zstep. wd_t. zstep.
      eapply KK; [wd_wb_eq 0| wd_lv_eq].
    - (* bs != 0, wrap 0: beqz s3 (not taken) ; add s3,8 ; j ; add s4,-1 ; beqz a0 (taken) *)
      zstep. wd_f. zstep. zstep. zstep. zstep. wd_t.
      eapply KK; [wd_wb_eq bs| wd_lv_eq].
    - (* bs != 0, wrap 1 *)
      zstep. wd_f. zstep. zstep. zstep. zstep. wd_f. zstep. zstep. wd_f. zstep. zstep.
      eapply KK; [wd_wb_eq bs| wd_lv_eq].
    - (* bs != 0, wrap 2 *)
      zstep. wd_f. zstep. zstep. zstep. zstep. wd_f. zstep. zstep. wd_t. zstep.
      eapply KK; [wd_wb_eq bs| wd_lv_eq].
  Qed.

  (** [wdA_u4]: back from the fourth dsl_u8 (a0 = b): s5 = b % 9 + 1 (the memory level) ; the fifth dsl_u8(V) *)
  Lemma wdA_u4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall y11 y12 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U5) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 (wz (b mod 9 + 1)) x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U4)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros BR K. unfold A_WD_RET_U4, A_WD_RET_U5 in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x138))) by (cbn; lia).
    (* zext.b a1,a0 ; li a2,57 ; mul ; srl 9 ; sll 3 ; subw ; subw ; add s5,a0,1 ; mv a0,s2 ; jal dsl_u8: b % 9 + 1 *)
    do 10 zstep.
    wd_gen K (wz (b mod 9 + 1)) K'. eapply K'. wd_byte_eq b BR.
  Qed.

  (** [wdA_u5]: back from the fifth dsl_u8 (a0 = b), s5 = ml: s6 = b % 5 (the strategy) ; + 0x184 *)
  Lemma wdA_u5 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (b ml : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 0 <= ml < 256 ->
    (forall y10 y11 y12 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz ml) (wz (b mod 5)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_INIT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz ml) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_U5)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros BR MLR K. unfold A_WD_RET_U5, A_WD_INIT in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x160))) by (cbn; lia).
    (* zext.b a1,a0 ; li a2,205 ; mul ; srl 10 ; sll 2 ; subw ; subw ; zext.b s5,s5 ; zext.b s6,a0: b % 5 *)
    do 9 zstep.
    wd_gen K (wz (b mod 5)) K1. wd_gen K1 (wz ml) K2.
    eapply K2; [ first [ reflexivity | (rewrite (wdA_land255 ml) by lia; reflexivity) ] | wd_byte_eq b BR ].
  Qed.

  (** [wdA_c1] + 0x184: deflateInit2_(s1, s4, 8, s3, s5, s6, the version string, 112) *)
  Lemma wdA_c1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (zs lv wb ml st : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_DI) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz zs) (wz lv) (wz 8) (wz wb)
                              (wz ml) (wz st) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__43) (wz 112)
                              (wz vA) (wz wb) (wz lv) (wz ml) (wz st) x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz wb) (wz lv) (wz ml) (wz st) x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_INIT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros K. unfold A_WD_INIT, A_WD_RET_DI in *.
    (* auipc ; li a2,8 ; addi a6 ; li a7,112 ; mv a0,s1 ; mv a1,s4 ; mv a3,s3 ; mv a4,s5 ; mv a5,s6 ; jal *)
    do 10 zstep. exact K.
  Qed.

  (** [wdA_c2]: back from deflateInit2_ (a0 = rc): s7 = rc ; dsl_note(V, fmt, s4, s3, s5, s6, s7) *)
  Lemma wdA_c2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (zs lv wb ml st : Z) (r : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NOTE) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz vA) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__83)
                              (wz lv) (wz wb) (wz ml) (wz st) r x17
                              (wz vA) (wz wb) (wz lv) (wz ml) (wz st) r (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) r x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz wb) (wz lv) (wz ml) (wz st) x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_DI)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros K. unfold A_WD_RET_DI, A_WD_RET_NOTE in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x1ac))) by (cbn; lia).
    (* mv s7,a0 ; auipc ; addi a1 ; mv a0,s2 ; mv a2,s4 ; mv a3,s3 ; mv a4,s5 ; mv a5,s6 ; mv a6,s7 ; jal *)
    do 10 zstep. exact K.
  Qed.

  (** [wdA_c3]: back from dsl_note: s7 == 0 -> s3 = s3 + 64 ; dsl_hput(V, K_DEF, s1, s3) | + 0x1d8 (s1 = 0 ; return) *)
  Lemma wdA_c3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (zs wb rr : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= rr < 2 ^ 64 ->
    (rr = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HPUT) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz vA) (wz 3) (wz zs)
                                 (wz (wb + 64)) x14 x15 x16 x17
                                 (wz vA) (wz (wb + 64)) x20 x21 x22 (wz rr) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (rr <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz wb) x20 x21 x22 (wz rr) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_NONE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz wb) x20 x21 x22 (wz rr) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_NOTE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros RR K0 K1. unfold A_WD_RET_NOTE, A_WD_RET_HPUT, A_WD_NONE in *.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x1d4))) by (cbn; lia).
    (* beqz s7 *)
    zstep. destruct (Z.eq_dec rr 0) as [R0|R1].
    - subst rr. brF_t G0. try clear G0.
      (* add s3,s3,64 ; li a1,3 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal *)
      do 6 zstep. exact (K0 eq_refl).
    - brF_f G0. try clear G0. exact (K1 R1).
  Qed.

  (** [wdA_c4]: back from dsl_hput: hn == 0 -> the return | the UBSan alignment test of hn ; the shadow check of *hn ;
      *hn = s3 ; the return *)
  Lemma wdA_c4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (hn n : Z) (hv : word)
      (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hn < 2 ^ 64 -> 2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (hn <> 0 -> SP <= hn /\ hn + 8 <= 2 ^ 47 /\ hn mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hv]
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [Z_to_bv 8 0] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) 1
                /\ Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 1 <= SP - 96) ->
    (hn = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz n) x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (hn <> 0 -> forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hn, hn + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] -> forall y10 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz n) x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz n) x20 x21 x22 x23 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.A_WD_RET_HPUT)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros HR S0 SH MI HNF KR KS. unfold A_WD_RET_HPUT, A_WD_RET in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrAU.f_want_def + 0x228))) by (cbn; lia).
    (* beqz s0 *)
    zstep. destruct (Z.eq_dec hn 0) as [H0|H1].
    - subst hn. brF_t G1. try clear G1. exact (KR eq_refl).
    - brF_f G1. try clear G1.
      destruct (HNF H1) as (HL & HH & H8 & CH & SHH & RH & RSH & SEP).
      pose proof (land7_mod8 hn ltac:(lia) H8) as L7.
      pose proof (shr3_leA hn ltac:(lia)) as Q0.
      pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
      (* and a0,s0,7 ; beqz a0 (taken: hn is 8-aligned) *)
      zstep. zstep. brF_t G2. try clear G2.
      sh1 SHH.
      (* + 0x6c: srl ; add ; lbu shadow(hn) ; bnez ; sd s3,0(s0) ; j *)
      zstep. zstep. zstep. zstep. shk. zstep. zstep.
      eapply KS; eassumption.
  Qed.
End Seg.
