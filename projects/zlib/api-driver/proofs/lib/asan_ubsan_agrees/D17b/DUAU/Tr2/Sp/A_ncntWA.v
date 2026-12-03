(*                      (                                    , the PROOF;                   ): the AU note_counters walk
   ncA_run, D17b/DUAU/Tr2/Sp/A_ncntWA.v (row asked of                   ), in Sp/A_notemsgWA.nmA_run's form. r2
   ASAN+UBSAN pin 82286177, symbol plus offset only (          dis/au_note_counters.dis):
     +0x0 add sp,-16 ; sd ra,8(sp) (a 16-byte frame) ; and a2,a1,7 ; bnez -> unimp +0x90 (UBSan's alignment of s; pv is
     8-aligned) ; auipc / ld 1296 (the GOT) ; ld a4 (the shadow base SHB) ; the shadow bytes of s+16, s+40, s+96 (lbu ;
     bnez -> the reports +0xa8 / +0xb0 / +0xb8, not taken: 0) and of s+88 (lb a6, then bnez a6 -> the partial check +0x94,
     not taken: 0) ; a4 := adler (s+96) ; a2 := total_in (s+16) ; a3 := total_out (s+40) ; a5 := data_type (lw, s+88) ;
     a1 := AddrAU.d___str__113 ("  tin=%lu tout=%lu adler=%08lx dtype=%d\n") ; ld ra ; add sp,16 ; j dsl_note.
   The walk reaches dsl_note's entry at the caller's sp with ra restored and the frame's 16 bytes the only memory change.
   The stream's four shadow bytes are zero (the caller has them from the slot's rep). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base.   (* au10_sxb0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* a shadow check's bnez on a literal 0 byte: not taken (A_notemsgWA.nm_shk, word for word) *)
Ltac nc_shk :=
  first [ if_false
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr b x y z w)) end
        | idtac ].
Ltac nc_probe tag :=
  idtac "NC-PROBE"; idtac tag;
  lazymatch goal with |- evtF _ _ _ (MS ?r _ ?pc _ _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail.

Definition A_NC : Z := AddrAU.f_note_counters.                  (** note_counters' entry on the AU pin *)
(* DATA CHECK (                  ;                            +               over the AU pin's unstripped ELF): the code's
   auipc / add at +0x7c computes EXACTLY AddrAU.d___str__113, whose bytes are "  tin=%lu tout=%lu adler=%08lx dtype=%d\n";
   AddrAU.a_note_counters_1 (the DU twin's AddrU name's AU namesake) is a different object (not that string) *)
Definition A_NC_FMT : Z := AddrAU.d___str__113.                  (** "  tin=%lu tout=%lu adler=%08lx dtype=%d\n" *)

(** lw of a 4-byte int cell holding a signed 32-bit value *)
Lemma ncA_sx32 : forall v, -2^31 <= v < 2^31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold sx32. rewrite Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  change (bv_modulus 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Section NcA.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [ncA_run] note_counters from its entry at sp (a0 = V, a1 = pv) to dsl_note's entry at sp (a1 = the format, a2 ..
      a5 = total_in, total_out, adler, data_type; ra restored); the frame [sp - 16, sp) is the only memory written *)
  Lemma ncA_run : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lo sp vA pv tin tout adl dty : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> lo + 16 <= sp -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
    mem_inv psegs m -> shbase_ok psegs m ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo ->
    0 <= tin < 2^64 -> 0 <= tout < 2^64 -> 0 <= adl < 2^64 -> -2^31 <= dty < 2^31 ->
    rw_cells psegs m (pv + 16) [C8 (wz tin)] -> rw_cells psegs m (pv + 40) [C8 (wz tout)] ->
    rw_cells psegs m (pv + 88) [C4 (wz dty)] -> rw_cells psegs m (pv + 96) [C8 (wz adl)] ->
    u8ro psegs m (shadow_of (pv + 16)) [Z_to_bv 8 0] -> u8ro psegs m (shadow_of (pv + 40)) [Z_to_bv 8 0] ->
    u8ro psegs m (shadow_of (pv + 88)) [Z_to_bv 8 0] -> u8ro psegs m (shadow_of (pv + 96)) [Z_to_bv 8 0] ->
    rng RNG (sp - 16) 16 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG pv 112 -> rng RNG (shadow_of pv) 14 ->
    (forall (m' : mem) (y16 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz A_NC_FMT) (wz tin) (wz tout) (wz adl) (wz dty) y16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_NC) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG m lo sp vA pv tin tout adl dty x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 ST LO HL SPH S16 MI SHB0 PV0 PV8 PVL TR TOR AR DR C16 C40 C88 C96 Z16 Z40 Z88 Z96
      RF RIMG RPV RSH K.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_NC, A_NC_FMT in *.
    unfold shadow_of in Z16, Z40, Z88, Z96, RSH.
    (* the shadow bytes lie below the stack, so the frame's stores keep them *)
    assert (SL : Z.shiftr (pv + 96) 3 + SHB + 1 <= sp - 16).
    { unfold HIGHMEM_LO, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SL16 : Z.shiftr (pv + 16) 3 + SHB + 1 <= sp - 16).
    { unfold HIGHMEM_LO, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SL40 : Z.shiftr (pv + 40) 3 + SHB + 1 <= sp - 16).
    { unfold HIGHMEM_LO, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SL88 : Z.shiftr (pv + 88) 3 + SHB + 1 <= sp - 16).
    { unfold HIGHMEM_LO, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* exact footprint facts for each access (the covering ones are the stream block's and its shadow's) *)
    assert (E16 : (pv + 16) ≫ 3 = pv ≫ 3 + 2)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E40 : (pv + 40) ≫ 3 = pv ≫ 3 + 5)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E88 : (pv + 88) ≫ 3 = pv ≫ 3 + 11)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E96 : (pv + 96) ≫ 3 = pv ≫ 3 + 12)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (RS16 : rng RNG ((pv + 16) ≫ 3 + SHB) 1) by (eapply rng_sub; [exact RSH| lia| lia]).
    assert (RS40 : rng RNG ((pv + 40) ≫ 3 + SHB) 1) by (eapply rng_sub; [exact RSH| lia| lia]).
    assert (RS88 : rng RNG ((pv + 88) ≫ 3 + SHB) 1) by (eapply rng_sub; [exact RSH| lia| lia]).
    assert (RS96 : rng RNG ((pv + 96) ≫ 3 + SHB) 1) by (eapply rng_sub; [exact RSH| lia| lia]).
    assert (RC16 : rng RNG (pv + 16) 8) by (eapply rng_sub; [exact RPV| lia| lia]).
    assert (RC40 : rng RNG (pv + 40) 8) by (eapply rng_sub; [exact RPV| lia| lia]).
    assert (RC88 : rng RNG (pv + 88) 4) by (eapply rng_sub; [exact RPV| lia| lia]).
    assert (RC96 : rng RNG (pv + 96) 8) by (eapply rng_sub; [exact RPV| lia| lia]).
    clear E16 E40 E88 E96.
    destruct (stk_carve psegs m lo sp 16 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 16) with 16 in ST1, FRj.
    pose proof (rw_cells_split_CB psegs m (sp - 16) [] 16 junk [] [8%nat; 8%nat] FRj eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2.
    assert (SPL : HIGHMEM_LO <= sp - 16) by lia. unfold HIGHMEM_LO in SPL.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,-16 ; sd ra,8(sp) *)
    zstep. replace (sp + -16) with (sp - 16) by lia. first [ zstep | nc_probe 1 ].
    (* and a2,a1,7 ; bnez a2 -> unimp: UBSan's alignment check of s, not taken (pv is 8-aligned) *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia. first [brF_f U0; try clear U0| if_false | nc_probe 2].
    (* auipc a2 ; ld a2,1296(a2) (the GOT) ; ld a4,0(a2) (the shadow base) *)
    first [ zstep | nc_probe 3 ]. first [ zstep | nc_probe 4 ]. first [ zstep | nc_probe 5 ].
    (* s + 16: add a2,a1,16 ; srl a3,a2,3 ; add a3,a3,a4 ; lbu a3,0(a3) ; bnez a3 *)
    zstep. zstep. zstep.
    replace (((pv + 16) mod 18446744073709551616) ≫ 3 + SHB) with ((pv + 16) ≫ 3 + SHB)
      by (rewrite Z.mod_small by lia; reflexivity).
    pose proof (u8ro_read psegs m0 ((pv + 16) ≫ 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ((pv + 16) ≫ 3 + SHB + 0))
                  Z16 eq_refl ltac:(lia) eq_refl) as RD16.
    rewrite Z.add_0_r in RD16.
    first [ zstep | nc_probe 6 ]. zstep. nc_shk.
    (* s + 40 *)
    zstep. zstep. zstep.
    replace (((pv + 40) mod 18446744073709551616) ≫ 3 + SHB) with ((pv + 40) ≫ 3 + SHB)
      by (rewrite Z.mod_small by lia; reflexivity).
    pose proof (u8ro_read psegs m0 ((pv + 40) ≫ 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ((pv + 40) ≫ 3 + SHB + 0))
                  Z40 eq_refl ltac:(lia) eq_refl) as RD40.
    rewrite Z.add_0_r in RD40.
    first [ zstep | nc_probe 7 ]. zstep. nc_shk.
    (* s + 96 *)
    zstep. zstep. zstep.
    replace (((pv + 96) mod 18446744073709551616) ≫ 3 + SHB) with ((pv + 96) ≫ 3 + SHB)
      by (rewrite Z.mod_small by lia; reflexivity).
    pose proof (u8ro_read psegs m0 ((pv + 96) ≫ 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ((pv + 96) ≫ 3 + SHB + 0))
                  Z96 eq_refl ltac:(lia) eq_refl) as RD96.
    rewrite Z.add_0_r in RD96.
    first [ zstep | nc_probe 8 ]. zstep. nc_shk.
    (* s + 88: add a5,a1,88 ; srl a2,a5,3 ; add a2,a2,a4 ; lb a6,0(a2) *)
    zstep. zstep. zstep.
    replace (((pv + 88) mod 18446744073709551616) ≫ 3 + SHB) with ((pv + 88) ≫ 3 + SHB)
      by (rewrite Z.mod_small by lia; reflexivity).
    pose proof (u8ro_read psegs m0 ((pv + 88) ≫ 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ((pv + 88) ≫ 3 + SHB + 0))
                  Z88 eq_refl ltac:(lia) eq_refl) as RD88.
    rewrite Z.add_0_r in RD88.
    first [ zstep | nc_probe 9 ]. rewrite ?AU_A10_base.au10_sxb0.
    (* ld a4,0(a3) (adler) ; ld a2,16(a1) (total_in) ; ld a3,40(a1) (total_out) ; bnez a6 (not taken) *)
    first [ zstep | nc_probe 10 ]. first [ zstep | nc_probe 11 ]. first [ zstep | nc_probe 12 ].
    first [ zstep | nc_probe 13 ]. nc_shk.
    (* lw a5,0(a5) (data_type) ; auipc a1 ; add a1,a1,-268 ; ld ra,8(sp) ; add sp,sp,16 ; j dsl_note *)
    first [ zstep | nc_probe 14 ]. rewrite ?(ncA_sx32 dty) by lia.
    zstep. zstep. first [ zstep | nc_probe 15 ]. zstep. replace (sp - 16 + 16) with sp by lia. zstep.
    first [ eapply K; [exact MU| exact WM| exact MI| exact ST] | nc_probe 16 ].
  Qed.
End NcA.
