(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   SPEED (             ,                      ,     ): 3 `do N zstep.` sentences are N single-zstep sentences in place (the same tactic run).
   RETARGET (             ; retarget_r5 of the r14 bundle,                 +               ): the 11-15 image top in the three SPI asserts is AddrAU.img_hi (proof only). *)
(* BOTH-image text Both/DUA/Zi/A_updwinFW.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the WALK part of the both twin of
   DUA/Zi/A_updwinF.v under the split by name, NOT built, NOT a delivery. THE FOUR WALKS ARE RE-WALKED on the both
   listing of updatewindow (B l.119826-       and the epilogue l.120016-      , read line by line): auwA_enterW_ok,
   auwA_enter0_ok, auwA_za0_ok, auwA_zaW_ok. Their STATEMENTS stand in the laid Both/DUA/Zi/A_updwinStmt and are
   untouched. The both code against the ASan code:
   - the prologue keeps copy in s3 and end in s1, the shadow base in s5, the state in s6, S + 88 in s2 and its
     shadow address in s7 (the laid statement's register files);
   - five trap checks (the one `unimp` at + 0x3a8): strm 8-aligned; the state not NULL and 8-aligned; and, before
     the zalloc call, wbits < 32 (`bgeu a2,a1` with a1 = 32); all hold by uwA_geo and 0 <= wbits < 31;
   - wbits is read with `lw` behind the shadow check of S + 68; opaque and zalloc are read after the two shadow
     checks of pv + 80 and pv + 64; `li s0,1 ; sllw a1,s0,a2` makes 1 << wbits;
   - back from zalloc: `lbu a1,0(s7) ; bnez ; sd a0,0(s2) ; beqz a0`: NULL goes to + 0x2f8 (`mv a0,s0`, s0 = 1) and
     the epilogue; a grant falls through to + 0x104.
   The comments below are the ASan template's except the lines marked BOTH. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_updwinF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2): the walk of DUA/Zi/A_updwinStmt's statements, updatewindow on
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   the set-16 dsl ASan image in the footprint form;        's DU/Zi/H_updwinU script replayed through FpKitA, plus the
   shadow checks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* b5: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF.

(* b5: the template's proof tactics (Local in the non-walk part, so they do not come through its Require) *)
(** shadow(P + off) = the atom base X + k when off = 56 + 8 k, in the stepper's rendering; E : id (X = shadow(P + 56)) *)
Local Ltac sh_at E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        replace (P + off) with (P + 56 + 8 * k) by lia; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinF.shr3_off by (Z.div_mod_to_equations; lia); lia).
(** the read fact of shadow byte k of a zero block H *)
Local Ltac sh_rd H k := A_u16.shz_rd H k.
(** zlib 1.4: shadow(P + off) = the atom base X + k, E : id (X = shadow(P + 68)), P 8-aligned (a hypothesis P mod 8 = 0) *)
Local Ltac sh_atS E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        match goal with H8 : P mod 8 = 0 |- _ => clear - H8 end; Z.div_mod_to_equations; lia).

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Lemma auwA_enterW_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_enterW.
Proof.
  unfold auwA_enterW.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS WC SZP SZS WR EB CB K.
  (* SETUP (enterW / enter0): placement, footprint, runtime cells, the shadow blocks at atom bases SVP / SVS *)
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_UW, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAU.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* PROLOGUE: the frame, the 13 saves *)
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 112%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* BOTH: mv s3,a2 ; and a2,a0,7 ; bnez a2 -> unimp: strm is 8-aligned *)
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
  (* BOTH: mv s1,a1 ; auipc ; ld GOT ; ld s5 = SHB ; add a1,a0,56 ; srl ; add ; lbu shadow(pv + 56) ; bnez *)
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. sh_at ESVP SVP pv 56 0. rewrite Z.add_0_r. sh_rd SZP 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false.
  (* BOTH: ld s6 = S ; beqz s6 -> unimp ; and a1,s6,7 ; bnez a1 -> unimp *)
  zstep. zstep. brF_f KU1. clear KU1. zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU2. clear KU2.
  (* BOTH: add s2,s6,88 ; srl s7 ; add s7 ; lbu a1 = shadow(S + 88) ; bnez *)
  zstep. zstep. zstep. sh_atS ESVS SVS S 88 3. sh_rd SZS 3.
  zstep. zstep. if_false.
  (* ld a1 = window *)
  zstep.
  (* BOTH: bnez a1 -> + 0x104 *)
  zstep. brF_t K2. clear K2.
  (* FOLD: the shadow blocks back in shz0 form; s7 back to shadow_of (S + 88) *)
  assert (SZP1 : shz0 psegs m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (rt_cellsA_munch _ _ m m0 RT MU ltac:(lia)) as RT1.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact (conj WC WCw) | exact SZP1 | exact SZS1].
Qed.

Lemma auwA_enter0_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_enter0.
Proof.
  unfold auwA_enter0.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext opq zah
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZA ZO WC SZP SZS WB OP ZAR ZAE EB CB K.
  (* SETUP (enterW / enter0) *)
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_UW, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAU.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* PROLOGUE *)
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 112%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* BOTH: mv s3,a2 ; and a2,a0,7 ; bnez a2 -> unimp *)
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
  (* BOTH: mv s1,a1 ; auipc ; ld GOT ; ld s5 = SHB ; add a1,a0,56 ; srl ; add ; lbu shadow(pv + 56) ; bnez *)
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. sh_at ESVP SVP pv 56 0. rewrite Z.add_0_r. sh_rd SZP 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false.
  (* BOTH: ld s6 = S ; beqz s6 -> unimp ; and a1,s6,7 ; bnez a1 -> unimp *)
  zstep. zstep. brF_f KU1. clear KU1. zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU2. clear KU2.
  (* BOTH: add s2,s6,88 ; srl s7 ; add s7 ; lbu a1 = shadow(S + 88) ; bnez *)
  zstep. zstep. zstep. sh_atS ESVS SVS S 88 3. sh_rd SZS 3.
  zstep. zstep. if_false.
  (* ld a1 = window *)
  zstep.
  (* bnez a1 (window = 0): fall through *)
  zstep. if_false.
  (* BOTH: add a1,s6,68 ; srl a2 ; add a2 ; lb a2 = shadow(S + 68) ; bnez a2 *)
  zstep. zstep. zstep.
  sh_atS ESVS SVS S 68 0. rewrite Z.add_0_r. sh_rd SZS 0. match goal with H : ov_read_bytes _ _ (wa (SVS + 0)) _ = _ |- _ => rewrite Z.add_0_r in H end.
  zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* BOTH: lw a2 = wbits ; li a1,32 ; bgeu a2,a1 -> unimp: wbits < 32 *)
  zstep. rewrite ?(sx32_small wbits) by lia. zstep. zstep. brF_f KU3. clear KU3.
  (* BOTH: add a1,a0,80 ; srl a3 ; add a3 ; lbu shadow(pv + 80) ; bnez *)
  zstep. zstep. zstep. sh_at ESVP SVP pv 80 3. sh_rd SZP 3. zstep. zstep. if_false.
  (* BOTH: add a1,a0,64 ; srl a3 ; add a3 ; lbu shadow(pv + 64) ; bnez *)
  zstep. zstep. zstep. sh_at ESVP SVP pv 64 1. sh_rd SZP 1. zstep. zstep. if_false.
  (* BOTH: ld a0 = opaque ; ld a3 = zalloc ; li s0,1 ; sllw a1 = 1 << wbits ; li a2,1 ; jalr a3 *)
  zstep. zstep. zstep. zstep.
  rewrite ?(unsigned_lit wbits) by lia. rewrite ?(shl1_swrap wbits) by lia.
  zstep. zstep.
  rewrite ret_pc_even by lia.
  (* FOLD *)
  assert (SZP1 : shz0 psegs m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (rt_cellsA_munch _ _ m m0 RT MU ltac:(lia)) as RT1.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact ZA | exact ZO | exact (conj WC WCw)
            | exact SZP1 | exact SZS1].
Qed.

Lemma auwA_za0_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_za0.
Proof.
  unfold auwA_za0.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR WC SZS K.
  (* SETUP (za0 / zaW): the state's shadow block at the atom base SVS *)
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_RA_ZA, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAU.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold shadow_of, SHB. sh_atS ESVS SVS S 88 3.
  pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* BOTH: lbu a1 = shadow(S + 88) ; bnez ; sd a0 -> window ; beqz a0 -> + 0x2f8 ; mv a0,s0 (s0 = 1) *)
  sh_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. if_true. zstep.
  (* the 13 restores ; add sp ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact (conj WC WCw) | exact SZS1].
Qed.

Lemma auwA_zaW_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_zaW.
Proof.
  unfold auwA_zaW.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP WR WC SZS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_RA_ZA, A_UW_WIN, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SS0 : 0 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold shadow_of, SHB. sh_atS ESVS SVS S 88 3.
  pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* BOTH: lbu a1 = shadow(S + 88) ; bnez ; sd a0 -> window ; beqz a0 (W <> 0): on at + 0x104 *)
  sh_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. brF_f K1. clear K1.
  assert (SZS1 : shz0 psegs m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  eapply K; [exact MU | exact WM | exact (conj WC WCw) | exact SZS1].
Qed.

End Walk.
