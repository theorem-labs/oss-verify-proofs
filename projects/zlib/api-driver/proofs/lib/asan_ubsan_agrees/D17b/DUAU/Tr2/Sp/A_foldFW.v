(*                        (              ,                    /       ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_foldFW.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_foldFW.v (            unreplayed edition, md5
   029335575c817911508b96892b6de8fa) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* seat V (            ; a subagent of            lent to             's Both/ layer),           , EDITION r5: the WALK
   of dsl_fold on the both image, a NEW text of the both layer (no ASan text of this name): the statement
   [dsl_fold_specA] (my NEW row V-8, ruled YES by         at          ; its V-place premises re-stated by my row
   V-8b, ruled YES by         at          ) and its proof. The statement's pieces (A_DSL_FOLDF, dsl_fold_postA) are
   in Both/DUA/Sp/A_foldF.v.
   ROW V-8b (WORDS; this edition): edition r4 asked [HIGHMEM_LO <= vA]; the one caller (dsl_vnote_v + 0x1f4, my
   Both/DUA/Sp/A_vnvAW) holds V only as the template's dsl_vnote_v_specA holds it: above the image, below 2^47, in
   LowMem or in HighMem. The premises are now those three, in the template's words:
   [AddrAU.img_hi <= vA -> vA + VSIZE <= 2^47 -> amem_rng vA VSIZE]: a WEAKER premise (r4's implies it).
   Notes kept from the earlier editions: the kit drops V's shadow fact at the frame store unless the list's length
   stands in the kit's form [HN81]; the read-fact tactic of Both/DUA/Sp/A_flag did not typecheck: the local [vrd]
   replaces it.
   TWO TEMPLATES (the layer's rule 11):              (fold_loop, dsl_fold_spec_: the UBSan twin: the FNV step, the
   two UBSan checks' "not taken", V's digest cell) and the laid both leaf walks Both/DUA/Sp/A_u8FW (frame 16, the
   shadow base through its GOT cell, V's shadow byte by granule, the return) and Both/DUA/Sp/A_serbytesFW (the loop's
   per-byte shadow read with the partial last granule).
   THE BOTH CODE, by the listing (                                          l.87896-     ):
     +0x00 add sp,-16 ; sd ra,8(sp)
     +0x08 and a3,a0,7 ; bnez -> +0xb0 unimp                                check 1: V 8-aligned
     +0x10 auipc ; ld a3 (the shadow base's GOT cell) ; ld a6,(a3)          a6 = SHB
     +0x1c add a0,a0,160 ; srl a4,a0,3 ; add a4,a4,a6 ; lbu a3,(a4) ; bnez -> report   shadow(V + 160)
     +0x30 ld a5,(a0)                                                       a5 = the digest
     +0x34 beqz a2 -> +0x98                                                 n = 0
     +0x38 li a7,0 ; not t0,a1 ; li a3,1 ; sll a3,a3,40 ; add t1,a3,435 ; mv a3,a1
     +0x50 THE LOOP: bltu t0,a7 -> unimp                                    check 2: P + i does not wrap
     +0x54 srl t2,a3,3 ; add t2,t2,a6 ; lb t2,(t2) ; bnez -> +0x88          the byte's shadow
     +0x64 lbu t2,(a1) ; add a7,1 ; add a2,-1 ; add a3,1 ; xor a5,a5,t2 ; mul a5,a5,t1 ; add a1,1 ; bnez a2 -> +0x50
     +0x84 j +0x98
     +0x88 and t3,a3,7 ; blt t3,t2 -> +0x64 ; (else report)                 the partial granule
     +0x98 lbu a1,(a4) ; bnez -> report ; sd a5,(a0)                        shadow(V + 160) again ; the digest
     +0xa4 ld ra,8(sp) ; add sp,16 ; ret *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* lts_land7, sxb_small, vsh *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.   (* shz_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_foldF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

(** the shadow length (Both/DUA/Sp/A_serbytesFW.nshz_valF's statement) *)
Lemma nshz_valFo : forall P len, 0 <= P -> 0 < len ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Section FoldF.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (* the read fact for V's shadow byte at granule [k] of its zero shadow [H] (Both/DUA/A_u16.shz_rd's form; the
     list fact as Both/DUA/Sp/A_serbytesFW's srd proves it) *)
  Local Ltac vrd H k :=
    lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (B + k)) H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) eq_refl) as RD
    end.

  (** THE LOOP at +0x50, from byte [i] of [n] (k = n - i bytes left), in the continuation form: the loop leaves for
      +0x98 with the digest of all n bytes in a5. No store: the memory is the same at both ends.
      Registers at the loop's head: a0 = V + 160 (kept), a1 = a3 = P + i, a2 = n - i, a4 = the shadow address of
      V + 160 (kept), a5 = the fold of the first i bytes, a6 = SHB, a7 = i, t0 = ~P, t1 = the FNV prime. *)
  Lemma fold_loopF : forall (k : nat) (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (P n i h0 : Z)
      (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x7 x8 x9 x10 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < P -> P + n <= 2^47 -> Z.of_nat (length bs) = n -> 0 <= i < n -> Z.of_nat k = n - i ->
    0 <= h0 < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P bs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr P 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)) ->
    (forall (y7 y28 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (wz (18446744073709551615 - P)) (wz 1099511628211) y7 x8 x9 x10
                  (wz (P + n)) (wz 0) (wz (P + n)) x14 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_fold h0 (map bv_unsigned bs))) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz n)
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
             F (wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fold + 0x98))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (wz (18446744073709551615 - P)) (wz 1099511628211) x7 x8 x9 x10
               (wz (P + i)) (wz (n - i)) (wz (P + i)) x14
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_fold h0 (map bv_unsigned (firstn (Z.to_nat i) bs)))) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz i)
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fold + 0x50))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros P0 P47 LEN Hi Hk Rh0 SZP MI PB RP RPS K; [lia|].
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (fnv_fold_range (map bv_unsigned (firstn (Z.to_nat i) bs)) h0 Rh0) as Rh.
    (* +0x50 bltu t0,a7 -> unimp: UBSan check 2 (P + i does not wrap) *)
    zstep. brF_f K0. clear K0.
    (* +0x54 srl t2,a3,3 ; +0x58 add t2,t2,a6 ; +0x5c lb t2 = shadow(P + i) ; +0x60 bnez: a whole granule (not taken)
       or the partial last one (taken to +0x88 ; and t3,a3,7 ; blt t3,t2 back to +0x64) *)
    zstep. zstep.
    destruct (shz_read psegs m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZP ltac:(lia)) as (ks & RDP & AOK).
    unfold shadow_of in RDP.
    assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                   /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
    { clear - P0 P47 Hi. rewrite nshz_valFo by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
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
    (* +0x64 lbu t2,0(a1) = the byte ; +0x68 add a7,1 ; +0x6c add a2,-1 ; +0x70 add a3,1 ; +0x74 xor a5,a5,t2 ;
       +0x78 mul a5,a5,t1 ; +0x7c add a1,1 *)
    all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    all: pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
    all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
    (* the register now holds the fold of the first i + 1 bytes (DU/Sp/H_fold.fold_loop's step) *)
    all: replace (wz (Z.lxor (fnv_fold h0 (map bv_unsigned (firstn (Z.to_nat i) bs))) (bv_unsigned b) * 1099511628211))
           with (wz (fnv_fold h0 (map bv_unsigned (firstn (Z.to_nat (i + 1)) bs))))
           by (rewrite Z.add_1_r, Z2Nat.inj_succ, (firstn_S_snoc _ _ _ NB), map_app by lia; cbn [map];
               rewrite fnv_fold_app1; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
               rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
    (* +0x80 bnez a2 *)
    all: zstep.
    all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
    (* the last byte: bnez not taken ; +0x84 j +0x98 *)
    1,3: brF_f Br; clear Br; zstep;
         replace (P + i + 1) with (P + n) by lia; replace (n - i + -1) with 0 by lia;
         replace (i + 1) with n by lia; rewrite firstn_all2 by lia; apply K.
    (* another byte: bnez taken to the loop's head *)
    all: brF_t Br; clear Br.
    all: replace (P + i + 1) with (P + (i + 1)) by lia.
    all: replace (n - i + -1) with (n - (i + 1)) by lia.
    all: eapply (IH Q RNG P n (i + 1) h0 bs m F fc); try eassumption; try lia.
  Qed.

  (** THE STATEMENT (my NEW row V-8): dsl_fold(V, P, n) as a function: entry at its first instruction with a0 = V,
      a1 = P, a2 = n; it returns to ra with sp as at the entry; V's digest is folded over the n bytes at P. *)
  Lemma dsl_fold_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA P n : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (bs : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA -> vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    Z.of_nat (length bs) = n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P bs ->
    (P + n <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= P) ->
    (0 < n -> 0 < P /\ P + n <= 2^47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> lo + 16 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= lo) -> (sp <= P \/ P + n <= lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) 81 ->
    (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_foldF.dsl_fold_postA x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA P n v bs lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz P) (wz n) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_foldF.A_DSL_FOLDF) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31.
    intros AL VI S47 AMR V WF SZV LEN PB APART HP MI ST LO LOA SEPV SEPP SHB0 FSTK FIMG FV FVS FP.
    unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_digest v WF) as Rdg. unfold zu64 in Rdg.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (V0 : 0 <= vA) by lia.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    unfold shadow_of in FVS.
    (* the kit's disjointness check reads the length of V's shadow list in this form (Both/DUA/Sp/A_u8FW's HN81) *)
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 16).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    (* row V-8b: V's shadow lies below V (V in HighMem) or above it (V in LowMem): the template's vnv_cntA's SV1 *)
    assert (SVR : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 160, vA + 168); (sp - 16, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    assert (HPh : id (0 < n -> 0 < P /\ P + n <= 2^47 /\ shz psegs m P n)) by exact HP. clear HP.
    pose proof (munch_refl [(vA + 160, vA + 168); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold A_DSL_FOLDF.
    (* +0x00 add sp,-16 ; +0x04 sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* +0x08 and a3,a0,7 ; +0x0c bnez -> unimp: UBSan check 1, V is 8-aligned *)
    zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.land7_mod8 vA) by lia. brF_f K0. clear K0.
    (* +0x10 auipc ; +0x14 ld the GOT cell ; +0x18 ld the shadow base ; +0x1c add a0,a0,160 ; +0x20 srl a4,a0,3 ;
       +0x24 add a4,a4,a6 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* +0x28 lbu a3 = shadow(V + 160) ; +0x2c bnez -> report: not taken *)
    vsh vA 160 SV ESV. vrd SZV 20. zstep. zstep. if_false.
    (* +0x30 ld a5,0(a0) = the digest ; +0x34 beqz a2 *)
    zstep. zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* n = 0: +0x98 lbu a1 = shadow(V + 160) ; bnez -> report ; sd a5,0(a0) ; ld ra ; add sp,16 ; ret *)
      brF_t K1. clear K1.
      vrd SZV 20. zstep. zstep. if_false.
      zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_fold_postA.
      do 14 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split.
      { vat_close. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite fnv_fold_nil. exact V. }
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split.
      { unfold shz0, VSIZE. rewrite N81. unfold shadow_of. unfold id in ESV. rewrite <- ESV. exact SZV. }
      intros NPOS. lia.
    - assert (NPOS : 0 < n) by lia.
      unfold id in HPh. destruct (HPh NPOS) as (P0 & P47 & SZP).
      destruct (FP NPOS) as (RP & RPS). unfold shadow_of in RPS.
      assert (SZPh : id (shz psegs m P n)) by exact SZP. clear SZP.
      brF_f K1. clear K1.
      (* +0x38 li a7,0 ; +0x3c not t0,a1 ; +0x40 li a3,1 ; +0x44 sll a3,a3,40 ; +0x48 add t1,a3,435 ; +0x4c mv a3,a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (lxor_ones64 P) by lia.
      (* the loop from byte 0 (the memory after the frame store: the bytes' shadow by the write set), then +0x98 *)
      lazymatch goal with MUH : munch _ m ?m1 |- _ =>
        assert (SZP1 : shz psegs m1 P n)
          by (unfold id in SZPh;
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
              [lia| lia| lia| exact BAND| exact SZPh| exact MUH]);
        pose proof (fold_loopF (Z.to_nat n)
                      (dsl_fold_postA x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA P n v bs lo m)
                      RNG P n 0 (mv_digest v) bs m1 F fc) as L0 end.
      rewrite !Z.add_0_r, Z.sub_0_r in L0.
      change (firstn (Z.to_nat 0) bs) with (@nil byte) in L0. cbn [map] in L0. rewrite fnv_fold_nil in L0.
      eapply L0; try eassumption; try lia.
      (* the continuation at +0x98: lbu a1 = shadow(V + 160) ; bnez -> report ; sd a5,0(a0) ; ld ra ; add sp,16 ; ret *)
      intros y7 y28.
      vrd SZV 20. zstep. zstep. if_false.
      zstep.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_fold_postA.
      do 14 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [vat_close; exact V|].
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split.
      { unfold shz0, VSIZE. rewrite N81. unfold shadow_of. unfold id in ESV. rewrite <- ESV. exact SZV. }
      intros _. unfold id in SZPh.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU].
  Qed.
End FoldF.
