(*                      (               , the dsl_ser_bytes part;            's assignment           and YES          ; api r2
           , ASAN+UBSAN pin             82286177, lps         ):                                , the AU twin of the 11-15 Both text
   below, by the shared                (                               +                , then                +                ).
   BYTECMP (                   , api-driver.asan-ubsan vs                          ): dsl_ser_bytes@dsl.c EQUAL 80/80, so the
   11-15 symbol + offset facts about it carry over unchanged. RETARGET r1: none (retarget_r5's .rt identical to the port).
   Every import is placed in       or is a sibling of this group (no PROVISIONAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   2 border Require(s) re-pointed at the twin's D17b/ texts, 5 line(s) changed; nothing else differs *)
(*        (          ; S5, a subagent of              lent to             's Both/ layer): the WALK of
   dsl_ser_bytes on the both image, a NEW text of the both layer (no ASan text of this name): the statement
   [dsl_ser_bytes_specA] (my NEW row 1,                           , ruled YES by              at       ; its addendum 1
   has the one premise pair that changed) and its
   proof. The statement's pieces (A_DSL_SER_BYTESF, ser_cellsF, dsl_ser_bytes_postA) are in Both/DUA/Sp/A_serbytesF.v.
   TWO TEMPLATES (the layer's rule 11):                  (ser_loop, dsl_ser_bytes_spec_: the UBSan twin: the FNV step,
   the cap, the four checks' "not taken") and DUA/Sp/A_serBytesA (ser_loopA, ser_bytesA: the ASan image's INLINE form of
   this loop: the shadow reads of S, S + 8, S + 16 and of each payload byte, the footprint form). The walk's shape is
   the laid Both/DUA/Sp/A_u8FW's (frame 16, the shadow base through its GOT cell, the return).
   THE BOTH CODE, by the listing (                                                   l.89799-     ):
     +0x00 add sp,-16 ; sd ra,8(sp) ; +0x08 beqz a2 -> +0x10c                              n = 0: the epilogue
     +0x0c and a3,a0,7 ; bnez -> unimp                                                     check 1: S 8-aligned
     +0x14 auipc ; ld a3 (the shadow base's GOT cell) ; ld a5,(a3)                         a5 = SHB
     +0x20 add a3,a0,8 ; srl a6,a3,3 ; add a6,a6,a5 ; lbu a4,(a6) ; bnez -> report         shadow(S + 8)
     +0x34 ld a4,(a3) ; lui t2 ; snez a7,a1 ; srl t0,a0,3 ; li t1,1 ; add t0,t0,a5 ; sll t3,t1,40 ; add t1,a4,1 ;
           add t2,a4,t2 ; srl a4,a4,22 ; snez a4,a4 ; add a4,a4,-1 ; and t2,a4,t2 ; add t3,t3,435 ; mv t4,a1 ; mv a4,a1
     +0x74 THE LOOP: beqz t2 -> +0xf0 (the cap)
     +0x78 bltu a4,a1 -> unimp ; seqz t5,a4 ; xor t5,a7,t5 ; beqz t5 -> unimp ; beqz a1 -> unimp     checks 2, 3, 4
     +0x8c srl t5,a4,3 ; add t5,t5,a5 ; lb t5,(t5) ; bnez -> +0xe0                         the byte's shadow
     +0x9c lbu t5,(t0) ; bnez -> report                                                    shadow(S)
     +0xa4 lbu t5,(t4) ; ld t6,(a0) ; xor t5,t6,t5 ; mul t5,t5,t3 ; sd t5,(a0)             the FNV step
     +0xb8 lbu t5,(a6) ; bnez -> report ; sd t1,(a3)                                       shadow(S + 8) ; the count
     +0xc4 add t1,1 ; add t2,1 ; add a2,-1 ; add a4,1 ; add t4,1 ; bnez a2 -> +0x74 ; j +0x10c
     +0xe0 and t6,a4,7 ; blt t6,t5 -> +0x9c ; (else report)                                the partial granule
     +0xf0 THE CAP: add a0,a0,16 ; srl a1,a0,3 ; add a1,a1,a5 ; lb a1,(a1) ; bnez -> +0x11c ; li a1,1 ; sw a1,(a0)
     +0x10c ld ra,8(sp) ; add sp,16 ; ret
   BUILT in my tree (F/trial/tm/tree, builds mgzs5-sbfw1 .. sbfw9): the cap counter's term on the both code is the
   UBSan twin's (                           ), not the ASan template's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* lts_land7, sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.   (* shz_munch, bytes_at_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serbytesF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

(** the shadow length (DUA/Sp/A_serBytesA.nshz_valB's statement) *)
Lemma nshz_valF : forall P len, 0 <= P -> 0 < len ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

(** the shadow address of an 8-aligned base plus 8 k (DUA/Sp/A_serBytesA.shr_off's statement) *)
Lemma shr_offF : forall S o k, S mod 8 = 0 -> 0 <= S -> o = 8 * k -> 0 <= k ->
  Z.shiftr (S + o) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
  = Z.shiftr S 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + k.
Proof.
  intros S o k H8 H0 Ho Hk. subst o.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_add by lia. lia.
Qed.

Section SerBytesF.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (* a zero shadow byte of S at offset [k] of its shadow [B], read at address [a] (DUA/Sp/A_serBytesA's srd) *)
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  (** THE LOOP at +0x74, from round [i] of [n] (k = n - i rounds left), in the continuation form of
      DUA/Sp/A_serBytesA.ser_loopA: c = |acc| bytes were taken before the call; the loop leaves for the epilogue at
      +0x10c with the cells of [ser_cellsF]. The frame is not touched by the loop: sp is any word here.
      Registers at the loop's head: a0 = S, a1 = P, a2 = n - i, a3 = S + 8, a4 = t4 = P + i, a5 = SHB, a6 = shadow(S + 8),
      a7 = (P != 0), t0 = shadow(S), t1 = c + 1 + i, t2 = c + i - 4 MiB, t3 = the FNV prime. *)
  Lemma ser_loopF : forall (k : nat) (Q : machine_state -> Prop)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (S QS P n i : Z) (acc : list Z) (tr : Z)
      (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 ->
    QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc <= 4194304 -> 0 <= i < n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P bs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m QS
      (repeat (Z_to_bv 8 0) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64
                        (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + i));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 tr)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 20 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG QS 3 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
      (Z.shiftr P 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)) ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S, S + 20)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF m' S acc tr (map bv_unsigned bs) n ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_ser_bytes + 0x10c))) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 QS)
            (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + 1 + i))
            (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + i - 4194304)) x8 x9
            (Z_to_bv 64 S) (Z_to_bv 64 P) (Z_to_bv 64 (n - i)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 (P + i))
            (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (QS + 1))
            (Z_to_bv 64 (Z.b2z (0 <? P))) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Z_to_bv 64 1099511628211)
            (Z_to_bv 64 (P + i)) x30 x31)
         F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_ser_bytes + 0x74))) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL Hi Hc Hk SZP MI PB SZS SC RS RQS RP RPS K; [lia|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZPh : id (shz psegs m P n)) by exact SZP. clear SZP.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    (* +0x74 beqz t2 (the cap counter) *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* THE CAP +0xf0: add a0,a0,16 ; srl a1,a0,3 ; add a1,a1,a5 ; lb a1 = shadow(S + 16) ; bnez not taken ;
         li a1,1 ; sw a1,0(a0) ; then the epilogue *)
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (shr_offF S 16 2) by lia. rewrite <- EQS.
      pose proof SZSh as SZS0. unfold id in SZS0.
      srd SZS0 2 (wa (QS + 2)).
      zstep. zstep. if_false.
      zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(first [ lia
                              | (Z.div_mod_to_equations; lia)
                              | (change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                                 Z.div_mod_to_equations; lia) ]).
      clear K0.
      (* +0x78 bltu a4,a1 -> unimp: UBSan check 2 (P + i does not wrap) *)
      zstep. brF_f K1. clear K1.
      (* +0x7c seqz t5,a4 ; +0x80 xor t5,a7,t5 ; +0x84 beqz t5 -> unimp: UBSan check 3 (the null pair) *)
      zstep. zstep. rewrite (ptr_guard_xor P (P + i)) by lia.
      zstep. brF_f K2. clear K2.
      (* +0x88 beqz a1 -> unimp: UBSan check 4 (P not NULL) *)
      zstep. brF_f K3. clear K3.
      (* +0x8c srl t5,a4,3 ; +0x90 add t5,t5,a5 ; +0x94 lb t5 = shadow(P + i) ; +0x98 bnez: a whole granule (not taken)
         or the partial last one (taken to +0xe0 ; and t6,a4,7 ; blt t6,t5 back to +0x9c) *)
      zstep. zstep.
      unfold id in SZPh.
      destruct (shz_read psegs m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPh ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite nshz_valF by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (P / 8 <= (P + i) / 8) by (apply Z.div_le_mono; lia).
        assert ((P + i) / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
      set (QP := Z.shiftr (P + i) 3 + SHB) in *.
      set (SPB := Z.shiftr P 3 + SHB) in *. set (NPB := Z.of_nat (nshz P n)) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QP) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QP) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      zstep.
      destruct (Z.eqb_spec ks 0) as [KZ|KN].
      1: (subst ks; zstep; if_false).
      2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_t K4; clear K4;
          zstep; zstep;
          rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
      (* +0x9c lbu t5,0(t0) = shadow(S) ; +0xa0 bnez -> report: not taken *)
      all: pose proof SZSh as SZS0; unfold id in SZS0.
      all: srd SZS0 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
      (* +0xa4 lbu t5,0(t4) = the byte ; +0xa8 ld t6,0(a0) = h ; +0xac xor t5,t6,t5 ; +0xb0 mul t5,t5,t3 *)
      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* +0xb4 sd t5,0(a0): the hash *)
      all: zstep.
      (* +0xb8 lbu t5,0(a6) = shadow(S + 8) ; +0xbc bnez -> report: not taken *)
      all: lazymatch goal with MUH : munch _ _ ?mf |- _ =>
             assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh;
                   eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact MUH| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                            repeat split; try exact I; lia]) end.
      all: srd SZS1 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      (* +0xc0 sd t1,0(a3): the count *)
      all: zstep.
      (* +0xc4 add t1,t1,1 ; +0xc8 add t2,t2,1 ; +0xcc add a2,a2,-1 ; +0xd0 add a4,a4,1 ; +0xd4 add t4,t4,1 ;
         +0xd8 bnez a2 *)
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      (* the last byte: bnez not taken ; +0xdc j the epilogue *)
      1,3: brF_f Br; clear Br; zstep;
           eapply K; [exact MU| exact WM| exact MI|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
      (* another byte: bnez taken to the loop's head *)
      all: brF_t Br; clear Br.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) acc tr bs); try eassumption; try lia.
      all: lazymatch goal with
           | |- shz _ _ _ _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
               [lia| lia| lia| exact BAND| exact SZPh| exact MU]
           | |- bytes_at _ _ _ (repeat _ _) =>
               unfold id in SZSh;
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch;
               [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                      repeat split; try exact I; lia]
           | |- forall _, _ =>
               intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' SC';
               eapply K; [eapply munch_trans; [exact MU| exact MU']| eapply wmono_trans; [exact WM| exact WM']
                         | exact MI'| exact SC']
           end.
  Qed.

  (** THE STATEMENT (my NEW row 1): dsl_ser_bytes(S, P, n) as a function: entry at its first instruction with a0 = S,
      a1 = P, a2 = n; it returns to ra with sp as at the entry. Every name of another text by its whole path. *)
  Lemma dsl_ser_bytes_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp S P n : Z)
      (acc : list Z) (tr : Z) (bs : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 acc));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 tr)] ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc <= 4194304 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    Z.of_nat (length bs) = n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P bs ->
    (P + n <= S \/ S + 20 <= P) ->
    (0 < n -> 0 < P /\ P + n <= 2^47
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= S \/ S + 20 <= lo) -> (sp <= P \/ P + n <= lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 20 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 3 ->
    (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)
                   (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.dsl_ser_bytes_postA
         x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp S P n acc tr bs lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S)
            (Z_to_bv 64 P) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.A_DSL_SER_BYTESF) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31.
    intros S8 SH S47 SC ACL SZS LEN PB APART HP MI ST LO LOA SEPS SEPP SHB0 FSTK FIMG RS RQS FP.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    unfold shadow_of in SZS, RQS.
    set (QS := Z.shiftr S 3 + SHB) in *. assert (EQS : QS = Z.shiftr S 3 + SHB) by reflexivity. clearbody QS.
    assert (QS3 : QS + 3 <= S).
    { rewrite EQS. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (QS0 : SHB <= QS) by (rewrite EQS; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (QSW : QS + 3 <= sp - 16).
    { rewrite EQS. unfold SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20); (sp - 16, sp)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS.
    assert (HPh : id (0 < n -> 0 < P /\ P + n <= 2^47 /\ shz psegs m P n)) by exact HP. clear HP.
    pose proof (munch_refl [(S, S + 20); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.A_DSL_SER_BYTESF.
    (* +0x00 add sp,-16 ; +0x04 sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* +0x08 beqz a2 *)
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* n = 0: +0x10c ld ra,8(sp) ; add sp,16 ; ret *)
      brF_t K0. clear K0.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.dsl_ser_bytes_postA.
      do 17 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF. left.
        rewrite N0 in LEN |- *. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite app_nil_r, Z.add_0_r.
        split; [lia| exact SC]. }
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split.
      { unfold shadow_of. rewrite <- EQS. unfold id in SZSh.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch;
          [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia]. }
      intros NP. lia.
    - assert (NPOS : 0 < n) by lia.
      unfold id in HPh. destruct (HPh NPOS) as (P0 & P47 & SZP).
      destruct (FP NPOS) as (RP & RPS). unfold shadow_of in RPS.
      assert (SZPh : id (shz psegs m P n)) by exact SZP.
      assert (NR : 0 <= n < 2^47) by lia.
      brF_f K0. clear K0.
      (* +0x0c and a3,a0,7 ; +0x10 bnez -> unimp: UBSan check 1 (S is 8-aligned) *)
      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 S) by lia. brF_f K1. clear K1.
      (* +0x14 auipc ; +0x18 ld the GOT cell ; +0x1c ld the shadow base ; +0x20 add a3,a0,8 ; +0x24 srl a6,a3,3 ;
         +0x28 add a6,a6,a5 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (shr_offF S 8 1) by lia. rewrite <- EQS.
      (* +0x2c lbu a4,0(a6) = shadow(S + 8) ; +0x30 bnez -> report: not taken *)
      lazymatch goal with MUH : munch _ m ?mf |- _ =>
        assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh;
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact MUH| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                       repeat split; try exact I; lia]);
        assert (SZP1 : shz psegs mf P n)
          by (unfold id in SZPh;
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
              [lia| lia| lia| exact BAND| exact SZPh| exact MUH]) end.
      srd SZS1 1 (wa (QS + 1)).
      zstep. zstep. if_false.
      (* +0x34 ld a4,0(a3) = c ; lui t2 ; snez a7,a1 ; srl t0,a0,3 ; li t1,1 ; add t0,t0,a5 ; sll t3,t1,40 ;
         add t1,a4,1 ; add t2,a4,t2 ; srl a4,a4,22 ; snez a4,a4 ; add a4,a4,-1 ; and t2,a4,t2 ; add t3,t3,435 ;
         mv t4,a1 ; mv a4,a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      (* the cap counter's term is the UBSan twin's (build mgzs5-sbfw5 printed it):                             *)
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serbytes.cap_ctr_bv (zlength acc)) by lia. rewrite <- EQS.
      (* the loop from round 0, then the epilogue *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        pose proof (ser_loopF (Z.to_nat n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.dsl_ser_bytes_postA
                      x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp S P n acc tr bs lo m)
                      RNG S QS P n 0 acc tr bs m1 F fc) as L0 end.
      rewrite !Z.add_0_r, Z.sub_0_r in L0.
      change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
      eapply L0; try eassumption; try lia.
      (* the continuation: +0x10c ld ra,8(sp) ; add sp,16 ; ret *)
      intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' SC'.
      lazymatch type of MU' with munch _ ?m1 _ =>
        assert (SZS2 : bytes_at psegs m' QS (repeat (Z_to_bv 8 0) 3))
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZS1| exact MU'| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                       repeat split; try exact I; lia]);
        assert (SZP2 : shz psegs m' P n)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
              [lia| lia| lia| exact BAND1| exact SZP1| exact MU']);
        clear SZS1 SZP1;
        transport_after_call psegs m1 m' MU' WM' end.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.dsl_ser_bytes_postA.
      do 17 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
      split; [exact SC'|].
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split; [unfold shadow_of; rewrite <- EQS; exact SZS2|].
      intros _. exact SZP2.
  Qed.
End SerBytesF.
