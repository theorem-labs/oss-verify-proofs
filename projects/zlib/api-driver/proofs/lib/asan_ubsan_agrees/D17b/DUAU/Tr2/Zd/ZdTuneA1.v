(*                      (                      ,                      ): AU D17b/DUAU/Tr2/Zd/ZdTuneA1 = the 11-15 Both route of      
   D17b/Both/DUA/Zd/ZdTuneA1.v (md5                                 , unreplayed; five-pattern replay guard OK): port_r4 +            ,
   then retarget_r5 +             (bundle                          ,                   ). DIS COMPARE AU r2 vs the 17b ASan+UBSan
   Both build (         's           ): deflateTune 512 bytes / 128 instructions on both, EQUAL up to addresses (2 differing
   normalised instructions = the low halves of two auipc + ld pairs: deflateTune+0x1c reads the .got slot holding
   __asan_shadow_memory_dynamic_address on both (               ); deflateTune+0xcc an 8-byte .rodata constant, value EQUAL
   (                 )). RETARGET: 2 FIXED rows (atnA_fp's image range), no REVIEW line. COMMENTS: three 11-15 image addresses
   removed (                    ). SPEED (    , proof-only): the MU' weakening's tauto ran over the whole context (5.128 s u in round
   tn1); it now runs after `clear - Hx`. Statements and proofs are otherwise the Both text's. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 257c4991cfec515edfa25f2a510d068e *)
(*                    (      's cut): the BOTH re-walk of DUA/Zd/ZdTuneA1.v (template md5         ). The both
   deflateTune (128 instructions) keeps 118 of the ASan 120 and adds four alignment checks to unimp (the
   stream at + 0x14, the state at + 0x7c and twice at its re-read, + 0xec / + 0xf0), closed by `Z.land pv 7 = 0` and
   `Z.land S 7 = 0` (USpTac.land7_mod8 on atnA_geo's premises); the stores' tail is at + 0xe0 and the status dispatch
   tests 42 before 666. No statement changed but the image length. The comment below is the ASan template's. *)
(*         (ASan deflate, deflateTune's whole call, part 1): the walk of deflateTune on the set-16 dsl ASan image
   (S17 dis deflateTune.s) in the footprint form, on a legal stream (ZdSetHeaderA1.ash_walkA's recipe: the
   shadow bytes at atom bases, sh_rd for each checked access): the 16-byte frame, deflateStateCheck inline (the same
   code as deflateSetHeader's, up to + 0xd0), then the four stores good_match (+204), max_lazy_match (+192),
   nice_match (+208), max_chain_length (+188), each behind its shadow check, and a0 = Z_OK. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DTN : Z := AddrAU.f_deflateTune.   (** both: deflateTune's entry *)

(** where things lie: the 16-byte frame on the thread stack in HighMem; the z_stream pv and the state's first 216 bytes
    apart from it and from each other *)
Definition atnA_geo (sp lo pv S : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 216 /\ (S + 216 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 216 <= pv) /\ AddrAU.img_hi <= S /\ AddrAU.img_hi <= pv /\ AddrAU.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state's first 216 bytes with their shadow *)
Definition atnA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 16) 16 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 216 /\ rng RNG (shadow_of S) 27.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Lemma atn_walkA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st good lazy nice chain : Z) (w188 w192 w204 w208 : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  atnA_geo sp lo pv S -> atnA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m (S + 188) [C4 w188] -> rw_cells psegs m (S + 192) [C4 w192] ->
  rw_cells psegs m (S + 204) [C4 w204] -> rw_cells psegs m (S + 208) [C4 w208] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 216 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     munch [(sp - 16, sp); (S + 188, S + 196); (S + 204, S + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rt_cellsA m' -> stk psegs m' lo sp ->
     rw_cells psegs m' (S + 188) [C4 (Z_to_bv 64 chain)] -> rw_cells psegs m' (S + 192) [C4 (Z_to_bv 64 lazy)] ->
     rw_cells psegs m' (S + 204) [C4 (Z_to_bv 64 good)] -> rw_cells psegs m' (S + 208) [C4 (Z_to_bv 64 nice)] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy)
             (Z_to_bv 64 nice) (Z_to_bv 64 chain) x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DTN) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st good lazy nice chain w188 w192 w204 w208 x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC C188 C192 C204 C208 SZP SZS ZA ZF SOK KG.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DTN in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 216) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (216 / 8)) with 27%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 16)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 27 <= sp - 16)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* the state's shadow lies apart from its first 216 bytes: the stores keep it *)
  assert (DJS : S + 216 <= Z.shiftr S 3 + 2147450880 \/ Z.shiftr S 3 + 2147450880 + 27 <= S)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - SM S0; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN27 : Z.of_nat (length (repeat (Z_to_bv 8 0) 27)) = 27) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 216 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* both: the facts the inserted alignment checks close on (`strm & 7`, `state & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; lia).
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-16 ; sd ra ; mv a6,a0 ; li a0,-2 ; beqz a6 *)
  zstep. carve_frame 16%nat ST. zstep.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* both: and a5,a6,7 ; bnez -> unimp (the stream is 8-aligned) *)
  zstep. zstep. brF_f KA. clear KA.
  (* auipc ; ld GOT ; ld t0 = SHB ; add a5,a6,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a5,a6,72 ; srl ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add a5,a6,56 ; srl t1 ; add t1 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* both: and t2,a7,7 ; bnez -> unimp (the state is 8-aligned) *)
  zstep. zstep. brF_f KB. clear KB.
  (* srl t2,a7,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; beq t2,a6 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  (* add a7,a7,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
  (* + 0xe0 (both; ASan + 0xd0), after the status test: the four stores *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall t2' a7' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7)) t2' x8 x9
                 (Z_to_bv 64 (-2)) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice) (Z_to_bv 64 chain)
                 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateTune + 0xe0)) fc None M0 (seg_rom psegs)))
  end.
  { intros t2' a7'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?Mc _) =>
      assert (MU' : munch [(sp - 16, sp); (S + 188, S + 196); (S + 204, S + 212)] m Mc)
        by (eapply munch_weaken; [| eassumption]; intros x Hx; cbn [outside] in Hx |- *; clear - Hx; tauto)   (*                 tauto on Hx only (5.1 s u over the whole context) *)
    end.
    clear MU.
    (* lbu shadow(pv + 56) ; bnez ; ld state *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    (* both: beqz a5 -> unimp (the state re-read is non-NULL) ; and a0,a5,7 ; bnez -> unimp *)
    zstep. brF_f KC. clear KC. zstep. zstep. brF_f KD. clear KD.
    (* add a0,a5,204 ; srl a6 ; add a6 ; lb shadow(S + 204) ; bnez ; sw a1 = good *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 204) 25. sh_rd SZS 25. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep.
    (* add a0,a5,192 ; srl a1 ; add a1 ; lb shadow(S + 192) ; bnez ; sw a2 = lazy *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 192) 24. sh_rd SZS 24. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep.
    (* add a0,a5,208 ; srl a1 ; add a1 ; lb shadow(S + 208) ; bnez ; sw a3 = nice *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 208) 26. sh_rd SZS 26. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep.
    (* add a1,a5,188 ; srl a0 ; add a0 ; lb shadow(S + 188) ; bnez ; li a0,0 ; sw a4 = chain ; ld ra ; add sp ; ret *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 188) 23. sh_rd SZS 23. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep.
    zstep. zstep. release_frame FR ST sp.
    zstep.
    apply evtF_done.
    try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
    eapply KG; try eassumption.
    eapply A_dkitF.rt_cellsA_hiW; [exact RT | eassumption | eassumption |].
    repeat (apply Forall_cons; [cbn [fst]; lia|]). apply Forall_nil. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42 (both: bltu taken ; li 42 ; beq taken) *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
  - (* 57 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 69 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 73 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 91 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 103 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 113 *)
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 666 (both: bltu taken ; li 42 ; beq not taken ; li 666 ; bne not taken ; j) *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_f K7. clear K7.
    zstep. apply TAIL.
Qed.

End Walk.
