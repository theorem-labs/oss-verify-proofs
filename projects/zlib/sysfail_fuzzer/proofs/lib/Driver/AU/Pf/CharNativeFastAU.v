(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipByteStore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Fast.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma address (base have:Z):
    0<base -> 0<=have<2^31 -> base+have<2^47 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall y12 y14 y15, ev m (pc 0x278) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (base+have)) y12 x13 y14 y15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x250) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz have) (wz base)
      x13 x14 (wz (base+have)) x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros BASE HAVE HI RI K. do 4 zstep.
    lazymatch goal with |- context [wz (base+ ?i)] => replace i with have by (Z.div_mod_to_equations;lia) end.
    zstep. brF_f B. clear B. do 4 zstep.
    rewrite (proj2 (Z.ltb_lt 0 base)) by lia. rewrite (proj2 (Z.ltb_ge (base+have) 1)) by lia. if_false.
    zstep. brF_f B. clear B.
    apply K.
  Qed.

  Lemma append_byte (dst c shadow:Z) (old:byte):
    0<=dst<2^47 -> 0<=shadow<=7 -> (shadow=0 \/ dst mod 8<shadow) ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m dst [C1 old] ->
    ov_read_bytes psegsAUS m (wa (shadow_of dst)) 1=Some [Z_to_bv 8 shadow] ->
    rng R dst 1 -> rng R (shadow_of dst) 1 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m' y12 y14,rw_cells psegsAUS m' dst [C1 (Z_to_bv 8 c)] ->
       munch [(dst,dst+1)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x28c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz dst) y12 x13 y14 x15 x16 x17 x18 (wz c) x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x278) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz dst) x12
      x13 x14 x15 x16 x17 x18 (wz c) x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros D SH SAFE MI CELL RD RR SR RI K.
    pose proof (GzipByteStore.store psegsAUS m dst c old MI CELL) as (W & MU & WM & IM).
    unfold shadow_of in RD,SR. do 3 zstep.
    assert (BYTE:sxb (Z_to_bv 8 shadow)=wz shadow).
    { unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
      unfold bv_swrap,bv_wrap,bv_half_modulus,bv_modulus. change (2^Z.of_N 8) with 256.
      change (256/2) with 128. Z.div_mod_to_equations;lia. }
    rewrite BYTE. zstep. destruct (Z.eq_dec shadow 0) as [E|NE].
    - brF_f B. zstep. eapply K;eassumption.
    - brF_t B. clear B. zstep. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      zstep. brF_t_by B ltac:(change (2^3) with 8 in *;pose proof (Z.mod_pos_bound dst 8 ltac:(lia));rewrite !zb_signed, !unsigned_lit in B by lia;destruct (Z.ltb_spec0 shadow (2^63));destruct (Z.ltb_spec0 (dst mod 8) (2^63));lia).
      zstep. eapply K;eassumption.
  Qed.
  Lemma count_byte (p avail:Z):
    0<=avail<2^31-1 -> mem_inv psegsAUS m -> 0<p -> gz_blkA m p -> gz_fpA R p ->
    rw_cells psegsAUS m (p+144) [C4 (wz avail)] -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m',rw_cells psegsAUS m' (p+144) [C4 (wz (avail+1))] -> munch [(p+144,p+148)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' (pc 0x2b4) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+16)) (wz 0) x12 (wz (shadow_of (p+144))) x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz (shadow_of (p+16))) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x28c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) x11 x12 (wz (shadow_of (p+144))) x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros AV MI P0 (AL & SZ & RV) (FP & FPS) CELL RI K.
    pose proof (munch_refl [(p+144,p+148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold shadow_of in *. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
    zstep. rewrite (sx32_small avail) by lia. zstep. zstep.
    do 3 zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false.
    replace (Z.shiftr (p+144) 3+SHB) with (SV+18) in K by
      (replace (Z.shiftr (p+144) 3) with (Z.shiftr p 3+18) by (rewrite <- (shr3_off p 18 0) by lia;reflexivity);unfold id in ESV;lia).
    try replace (Z.shiftr (p+16) 3+SHB) with (SV+2) in K by
      (replace (Z.shiftr (p+16) 3) with (Z.shiftr p 3+2) by (rewrite <- (shr3_off p 2 0) by lia;reflexivity);unfold id in ESV;lia).
    eapply K;eassumption.
  Qed.
End Fast.

Section Append.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma append (p base have avail pos c marker:Z) old :
    let dst:=base+have in 0<p -> gz_blkA m p -> gz_fpA R p -> 0<base -> 0<=have<2^31 -> dst<2^47 ->
    0<=avail<2^31-1 -> -2^63<=pos<2^63-1 -> -2^31<=c<2^31 ->
    amem_rng dst 1 -> (dst+1<=p \/ p+248<=dst) -> 0<=marker<=7 -> (marker=0 \/ dst mod 8<marker) ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m dst [C1 old] -> rw_cells psegsAUS m (p+144) [C4 (wz avail)] ->
    rw_cells psegsAUS m (p+16) [C8 (wz pos)] ->
    ov_read_bytes psegsAUS m (wa (shadow_of dst)) 1=Some [Z_to_bv 8 marker] ->
    rng R dst 1 -> rng R (shadow_of dst) 1 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m' v12 v14 v15 v23,mem_inv psegsAUS m' -> wmono psegsAUS m m' ->
       munch [(dst,dst+1);(p+144,p+148);(p+16,p+24)] m m' ->
       rw_cells psegsAUS m' dst [C1 (Z_to_bv 8 c)] -> rw_cells psegsAUS m' (p+144) [C4 (wz (avail+1))] ->
       rw_cells psegsAUS m' (p+16) [C8 (wz (pos+1))] -> ev m' (pc 0x2d0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (c mod 256)) (wz (pos+1)) v12 (wz (shadow_of (p+144))) v14 v15 x16 x17 x18 (wz c) (wz p) x21 x22 v23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x250) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) (wz have) (wz base) (wz (shadow_of (p+144))) x14 (wz (base+have)) x16 x17 x18 (wz c) (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    cbv zeta. intros P BLOCK FP BASE HAVE DST AV POS CHAR AM GAP MARK SAFE MI BYTE COUNT OFF READ RD RSH RI K.
    eapply address;try solve [eassumption|lia].
    intros v12 v14 v15. eapply append_byte;try solve [eassumption|lia].
    intros m1 v12' v14' B1 MU1 WM1 IM1.
    assert (BK1:gz_blkA m1 p).
    { eapply GzHandleSAU.gz_blkA_munch;[lia| |exact BLOCK|exact MU1].
      intros x B. cbn [outside fst snd]. unfold amem_rng in AM. lia. }
    assert (C1':rw_cells psegsAUS m1 (p+144) [C4 (wz avail)]) by
      (eapply rw_cells_transport;[exact COUNT|exact MU1|exact WM1|cbn [disjoint_from fst snd cells_size csize];lia]).
    eapply count_byte;try eassumption.
    intros m2 C2 MU2 WM2 IM2.
    assert (O2:rw_cells psegsAUS m2 (p+16) [C8 (wz pos)]).
    { eapply rw_cells_transport;[|exact MU2|exact WM2|cbn [disjoint_from fst snd cells_size csize];lia].
      eapply rw_cells_transport;[exact OFF|exact MU1|exact WM1|cbn [disjoint_from fst snd cells_size csize];lia]. }
    pose proof BLOCK as (PA & S0 & PR). pose proof FP as (RP & SR).
    assert (PL:0<=p+16<2^47) by (unfold amem_rng,SHB in PR;lia).
    assert (A16:(p+16) mod 8=0) by (Z.div_mod_to_equations;lia).
    assert (S16:shadow_of (p+16)=shadow_of p+2) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    assert (SBD:0<=shadow_of (p+16)<2^47) by (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    assert (BK2:gz_blkA m2 p).
    { eapply GzHandleSAU.gz_blkA_munch;[lia| |exact BK1|exact MU2].
      intros x B. cbn [outside fst snd]. unfold amem_rng in PR. lia. }
    assert (READ16:ov_read_bytes psegsAUS m2 (wa (shadow_of (p+16))) 1=Some [Z_to_bv 8 0]).
    { rewrite S16. destruct BK2 as (_ & ZB & _). unfold shz0 in ZB. rewrite GzHandleSAU.nshz_248 in ZB by lia.
      shz_rd ZB 2. assumption. }
    rewrite GzHandleSAU.nshz_248 in SR by lia.
    eapply CharNativeResultAU.advance with (shadow:=shadow_of (p+16));try solve [eassumption|lia|solve_rng|rewrite S16;eapply rng_sub;[exact SR|lia|cbn;lia]].
    intros m3 O3 MU3 WM3 IM3. eapply K;try eassumption.
    - exact (wmono_trans psegsAUS m m2 m3 (wmono_trans psegsAUS m m1 m2 WM1 WM2) WM3).
    - intros x OUT. cbn [outside fst snd] in OUT. rewrite MU3,MU2,MU1;cbn [outside fst snd];intuition lia.
    - eapply rw_cells_transport;[|exact MU3|exact WM3|cbn [disjoint_from fst snd cells_size csize];lia].
      eapply rw_cells_transport;[exact B1|exact MU2|exact WM2|cbn [disjoint_from fst snd cells_size csize];lia].
    - eapply rw_cells_transport;[exact C2|exact MU3|exact WM3|cbn [disjoint_from fst snd cells_size csize];lia].
  Qed.
End Append.
