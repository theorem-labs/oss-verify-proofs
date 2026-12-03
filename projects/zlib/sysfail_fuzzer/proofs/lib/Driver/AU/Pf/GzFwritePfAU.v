(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWriteFPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZGU_84 : Z := (addr! (AddrAUS.f_gzfwrite + 84)).     
Definition GZGU_140 : Z := (addr! (AddrAUS.f_gzfwrite + 140)).   
Definition GZGU_172 : Z := (addr! (AddrAUS.f_gzfwrite + 172)).   
Definition GZGU_180 : Z := (addr! (AddrAUS.f_gzfwrite + 180)).   
Definition GZGU_200 : Z := (addr! (AddrAUS.f_gzfwrite + 200)).   
Definition GZGU_204 : Z := (addr! (AddrAUS.f_gzfwrite + 204)).   
Definition GZGU_224 : Z := (addr! (AddrAUS.f_gzfwrite + 224)).   
Definition GZGU_236 : Z := (addr! (AddrAUS.f_gzfwrite + 236)).   
Definition GZGU_240 : Z := (addr! (AddrAUS.f_gzfwrite + 240)).   

Definition gzgu_frame (j : list byte) (x1 x8 x9 x18 x19 : word) : list cell :=
  [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition gzgu_any (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).

Lemma gzgu_divu_wz : forall a b, 0 <= a < 2 ^ 64 -> 0 < b < 2 ^ 64 -> mul_div M_DIVU (wz a) (wz b) = wz (a / b).
Proof.
  intros a b Ha Hb. rewrite SeqExec.m_divu by (rewrite unsigned_lit by lia; lia).
  unfold SeqExec.v_divu. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Section GzFwritePfAU.
  Context {rc : runConstT}.

  Lemma gzgu_headAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p mode sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 48) 48 ->
    0 < p -> rw_cells psegsAUS m (p + 24) [C4 (wz mode)] -> 0 <= mode < 2 ^ 31 ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 48 \/ sp <= p) ->
    (mode <> GZFU_WRITE_MODE -> forall (m' : mem) (j : list byte) (y14 y16 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 48) ->
       rw_cells psegsAUS m' (sp - 48) (gzgu_frame j x1 x8 x9 x18 x19) ->
       evtF psegsAUS RNG Q
         (gzgu_any x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) y14 (wz SHB) y16 x17 x18 x19 x20 x21 x22 x23
            x24 x25 x26 x27 x28 x29 x30 x31 F GZGU_236 fc m')) ->
    (mode = GZFU_WRITE_MODE -> forall (m' : mem) (j : list byte) (y14 y16 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 48) ->
       rw_cells psegsAUS m' (sp - 48) (gzgu_frame j x1 x8 x9 x18 x19) ->
       evtF psegsAUS RNG Q
         (gzgu_any x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz p) y14 (wz SHB) y16 x17 x18 x19 x20 x21 x22 x23
            x24 x25 x26 x27 x28 x29 x30 x31 F GZGU_84 fc m')) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                                (wz p) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p mode sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD MDR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzgu_any, GZGU_84, GZGU_236, GZFU_WRITE_MODE, gzgu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; lia).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 48) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
    
    zstep. zstep. brF_f B0. clear B0.
    
    zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV.
    
    shz_rd SZ 3. zstep. zstep. if_false. zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep.
    replace (sp + -48) with (sp - 48) in * by lia.
    destruct (Z.eq_dec mode 31153) as [E | NE].
    - brF_f B0. clear B0.
      eapply (K1 E); [exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_t B0. clear B0.
      eapply (K0 NE); [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

  Lemma gzgu_p84AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p er ag sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (we : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 120) [C4 we] -> sx32 we = wz er -> - 2 ^ 31 <= er < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 76) [C4 (wz ag)] -> 0 <= ag < 2 ^ 31 ->
    ((er = 0 \/ ag <> 0) -> forall y14 y15 y16 : word, evtF psegsAUS RNG Q
       (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz p) y14 y15 y16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZGU_140 fc m)) ->
    (er <> 0 -> ag = 0 -> forall y14 y15 y16 : word, evtF psegsAUS RNG Q
       (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz p) y14 y15 y16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZGU_236 fc m)) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz p) a4 (wz SHB) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_84 fc m).
  Proof.
    intros RNG Q p er ag sp m F fc we ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG P0 (AL & SZ & RV) (FP & FPS) CER HE ERR CAG AGR KW K0.
    unfold gzgu_any, GZGU_84, GZGU_140, GZGU_236 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    
    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep. rewrite HE. zstep.
    destruct (Z.eq_dec er 0) as [E0 | E0].
    - brF_t B0. clear B0. exact (KW (or_introl E0) _ _ _).
    - brF_f B0. clear B0.
      
      zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep.
      rewrite (sx32_small ag) by lia. zstep.
      destruct (Z.eq_dec ag 0) as [A0 | A0].
      + brF_t B0. clear B0. exact (K0 E0 A0 _ _ _).
      + brF_f B0. clear B0. exact (KW (or_intror A0) _ _ _).
  Qed.

  Lemma gzgu_p140AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzgu_any (wz GZGU_172) sp gp tp t0 t1 t2 a3 a0 a3 (wz 0) (wz 0) a3 a4 a5 a6 a7 a1 a2 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_140 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzgu_any, GZGU_140, GZGU_172 in *.
    
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzgu_p172AU : forall (RNG : footprint) (Q : machine_state -> Prop) (ni sz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> 0 <= ni < 2 ^ 64 -> 0 <= sz < 2 ^ 64 ->
    (2 ^ 64 <= sz * ni -> forall y12 : word, evtF psegsAUS RNG Q
       (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 y12 a3 a4 a5 a6 a7 (wz sz) (wz ni) s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZGU_180 fc m)) ->
    (sz * ni < 2 ^ 64 -> forall y12 : word, evtF psegsAUS RNG Q
       (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 y12 a3 a4 a5 a6 a7 (wz sz) (wz ni) s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZGU_204 fc m)) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz sz) (wz ni) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_172 fc m).
  Proof.
    intros RNG Q ni sz sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG NR SR KO KF.
    unfold gzgu_any, GZGU_172, GZGU_180, GZGU_204 in *.
    
    zstep. zstep.
    assert (PB : 0 <= sz * ni < 2 ^ 64 * 2 ^ 64) by nia.
    set (P := sz * ni) in *.
    pose proof (Z.shiftr_div_pow2 P 64 ltac:(lia)) as EQ.
    pose proof (Z.div_mod P (2 ^ 64) ltac:(lia)) as DM.
    pose proof (Z.mod_pos_bound P (2 ^ 64) ltac:(lia)) as MB.
    set (q := Z.shiftr P 64) in *.
    assert (QR : 0 <= q < 2 ^ 64)
      by (rewrite EQ; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite <- EQ in DM. clearbody q.
    destruct (Z.eq_dec q 0) as [Q0 | Q0].
    - brF_t B0. clear B0. exact (KF ltac:(lia) _).
    - brF_f B0. clear B0. exact (KO ltac:(lia) _).
  Qed.

  Lemma gzgu_p204AU : forall (RNG : footprint) (Q : machine_state -> Prop) (ni sz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> 0 <= ni < 2 ^ 64 -> 0 <= sz < 2 ^ 64 ->
    0 <= sz * ni < 2 ^ 64 ->
    (sz * ni = 0 -> forall y12 : word, evtF psegsAUS RNG Q
       (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 y12 a3 a4 a5 a6 a7 (wz sz) (wz ni) s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZGU_236 fc m)) ->
    (sz * ni <> 0 -> evtF psegsAUS RNG Q
       (gzgu_any (wz GZGU_224) sp gp tp t0 t1 t2 s0 s1 s0 s1 (wz (sz * ni)) a3 a4 a5 a6 a7 (wz sz) (wz ni) s4 s5 s6 s7
          s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_write fc m)) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz sz) (wz ni) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_204 fc m).
  Proof.
    intros RNG Q ni sz sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG NR SR PB KZ KW.
    unfold gzgu_any, GZGU_204, GZGU_224, GZGU_236 in *.
    
    zstep. zstep.
    set (P := sz * ni) in *. clearbody P.
    destruct (Z.eq_dec P 0) as [P0 | P0].
    - brF_t B0. clear B0. exact (KZ P0 _).
    - brF_f B0. clear B0.
      
      zstep. zstep. zstep. exact (KW P0).
  Qed.

  Lemma gzgu_p224AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> 0 < sz < 2 ^ 64 ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 (mul_div M_DIVU a0 (wz sz)) a1 a2 a3 a4 a5 a6 a7 (wz sz) s3 s4 s5 s6 s7 s8
         s9 s10 s11 t3 t4 t5 t6 F GZGU_240 fc m) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz sz) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_224 fc m).
  Proof.
    intros RNG Q sz sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG SR K.
    unfold gzgu_any, GZGU_224, GZGU_240 in *.
    
    zstep. brF_f B0. clear B0. zstep. zstep. exact K.
  Qed.

  Lemma gzgu_p180AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzgu_any (wz GZGU_200) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-2)) (wz AddrAUS.d_gzwrite____str__1) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_180 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzgu_any, GZGU_180, GZGU_200 in *.
    
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzgu_p200AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_236 fc m) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_200 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzgu_any, GZGU_200, GZGU_236 in *.
    zstep. exact K.
  Qed.

  Lemma gzgu_p236AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_240 fc m) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_236 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzgu_any, GZGU_236, GZGU_240 in *.
    zstep. exact K.
  Qed.

  Lemma gzgu_epiAU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (x1 x8 x9 x18 x19 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 48) 48 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 48) -> lo + 48 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAUS m (sp - 48) (gzgu_frame j x1 x8 x9 x18 x19) ->
    (stk psegsAUS m lo sp ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (gzgu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZGU_240 fc m).
  Proof.
    intros RNG Q sp lo m F fc j x1 x8 x9 x18 x19 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
      s9 s10 s11 t3 t4 t5 t6 RIMG RSTK MI ST LO SPH FR K.
    unfold gzgu_any, GZGU_240, gzgu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 48) with (sp + -48) in * by lia.
    
    zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzFwritePfAU.
