(* SPDX-License-Identifier: MIT *)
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


Section Buffer.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma size_branch (p:Z) (sz:word):
    mem_inv psegsAUS m -> 0<p -> gz_blkA m p -> gz_fpA R p ->
    rw_cells psegsAUS m (p+40) [C4 sz] -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (sx32 sz=wz 0 -> ev m (pc 0x318) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+40)) (wz 0) x12 x13 (sx32 sz) x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (sx32 sz<>wz 0 -> ev m (pc 0x1c0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+40)) (wz 0) x12 x13 (sx32 sz) x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x1a4) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 (AL & SZ & RV) (FP & FPS) CELL RI EMPTY LIVE.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    do 3 zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false. zstep. zstep.
    destruct (bv_eqb (sx32 sz) (wz 0)) eqn:E.
    - apply EMPTY. apply bv_eq. now apply Z.eqb_eq.
    - apply LIVE. intro H. rewrite H in E. discriminate.
  Qed.

  Lemma avail_branch (p avail:Z):
    mem_inv psegsAUS m -> 0<p -> gz_blkA m p -> gz_fpA R p -> 0<=avail<2^32 ->
    rw_cells psegsAUS m (p+144) [C4 (wz avail)] -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (avail=0 -> ev m (pc 0x1e8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz (shadow_of (p+144))) x14 (wz avail) (wz (Z.shiftr (p+136) 3)) x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (avail<>0 -> ev m (pc 0x20c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz (shadow_of (p+144))) x14 (wz avail) (wz (Z.shiftr (p+136) 3)) x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x1c0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 (AL & SZ & RV) (FP & FPS) RANGE CELL RI EMPTY LIVE.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (S144:shadow_of (p+144)=SV+18).
    { unfold shadow_of. replace (Z.shiftr (p+144) 3) with (Z.shiftr p 3+18)
        by (rewrite <- (shr3_off p 18 0) by lia;reflexivity). unfold id in ESV;lia. }
    rewrite S144 in EMPTY,LIVE.
    do 3 zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false. zstep.
    rewrite zx32_smallL by lia. do 4 zstep. destruct (Z.eq_dec avail 0) as [E|E].
    - brF_f B. apply EMPTY. exact E.
    - brF_t B. apply LIVE. exact E.
  Qed.
  Lemma reset_next (p:Z) (base old:word):
    mem_inv psegsAUS m -> 0<p -> gz_blkA m p -> gz_fpA R p ->
    rw_cells psegsAUS m (p+48) [C8 base] -> rw_cells psegsAUS m (p+136) [C8 old] ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m', rw_cells psegsAUS m' (p+136) [C8 base] -> munch [(p+136,p+144)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> ev m' (pc 0x20c)
       (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (p+48)) (wz (p+136))
      x13 x14 x15 (wz (Z.shiftr (p+136) 3)) base x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x1e8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (p+48)) (wz (p+136))
      x13 x14 x15 (wz (Z.shiftr (p+136) 3)) x17 x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 (AL & SZ & RV) (FP & FPS) BASE OLD RI K.
    pose proof (munch_refl [(p+136,p+144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    do 2 zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep.
    replace (Z.shiftr (p+136) 3) with (Z.shiftr p 3+17) in K by (rewrite <- (shr3_off p 17 0) by lia;reflexivity).
    eapply K;eassumption.
  Qed.
  Lemma room_branch (p base next avail size:Z):
    mem_inv psegsAUS m -> 0<p -> gz_blkA m p -> gz_fpA R p ->
    0<base<=next -> 0<=avail -> next+avail<2^47 -> 0<size<2^31 -> next+avail-base<2^31 ->
    rw_cells psegsAUS m (p+48) [C8 (wz base)] -> rw_cells psegsAUS m (p+136) [C8 (wz next)] ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (next+avail-base<size -> forall temp,ev m (pc 0x250) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (next+avail-base)) (wz base) x13 (wz size) (wz (next+avail)) temp x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (size<=next+avail-base -> forall temp,ev m (pc 0x318) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (next+avail-base)) (wz base) x13 (wz size) (wz (next+avail)) temp x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x20c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (p+48)) (wz (p+136)) x13 (wz size) (wz avail) (wz (Z.shiftr (p+136) 3)) x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI P0 (AL & SZ & RV) (FP & FPS) BN AV HIGH SR HR BASE NEXT RI FAST SLOW.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV:=Z.shiftr p 3 + SHB) in *. assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
    do 3 zstep. brF_f B. clear B.
    do 4 zstep.
    rewrite (proj2 (Z.ltb_lt 0 next)) by lia. rewrite (proj2 (Z.ltb_ge (next+avail) 1)) by lia. if_false.
    do 2 zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    do 3 zstep.
    assert (H32:(next+avail-base) mod 2^32=next+avail-base) by (apply Z.mod_small;lia).
    pose proof (GzPutcWalkP.swrap32_have (next+avail) base ltac:(rewrite H32;lia)) as SW.
    rewrite H32,(Z.mod_small (next+avail) 18446744073709551616) in SW by lia.
    rewrite SW.
    destruct (Z_lt_ge_dec (next+avail-base) size) as [LT|GE].
    - brF_f B. apply FAST. lia.
    - brF_t B. apply SLOW. lia.
  Qed.
End Buffer.
