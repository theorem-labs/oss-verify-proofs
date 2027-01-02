(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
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

Definition GZSU_88 : Z := (addr! (AddrAUS.f_gzputs + 88)).     
Definition GZSU_144 : Z := (addr! (AddrAUS.f_gzputs + 144)).   
Definition GZSU_164 : Z := (addr! (AddrAUS.f_gzputs + 164)).   
Definition GZSU_176 : Z := (addr! (AddrAUS.f_gzputs + 176)).   
Definition GZSU_204 : Z := (addr! (AddrAUS.f_gzputs + 204)).   
Definition GZSU_228 : Z := (addr! (AddrAUS.f_gzputs + 228)).   
Definition GZSU_248 : Z := (addr! (AddrAUS.f_gzputs + 248)).   

Definition gzsu_frame (j : list byte) (x1 x8 x9 x18 x19 : word) : list cell :=
  [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition gzsu_any (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).

Lemma gzsu_swrap_mod : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  bv_swrap 32 (r mod ltac:(let v := eval vm_compute in (2 ^ 64) in exact v) + 0) = r.
Proof.
  intros r R. rewrite Z.add_0_r.
  match goal with |- context [r mod ?m] => set (M64 := m) end.
  assert (EM : M64 = 2 ^ 64) by reflexivity.
  destruct (Z_lt_dec r 0) as [N | P].
  - rewrite <- (Z.mod_unique r M64 (-1) (r + M64)) by (rewrite EM; lia).
    unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
    replace (r + M64 + 2 ^ 31) with (r + 2 ^ 31 + 2 ^ 32 * 2 ^ 32) by (rewrite EM; lia).
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by (rewrite EM; lia). apply SysStep.swrap32_small. lia.
Qed.

Lemma gzsu_res_word : forall n put, 0 <= n < 2 ^ 31 -> 0 <= put < 2 ^ 31 ->
  wz (Z.lor ((0 - Z.land (Z.b2z (0 <? n)) (Z.b2z (put <? 1)))
               mod ltac:(let v := eval vm_compute in (2 ^ 64) in exact v)) put)
  = wz (if (0 <? n) && (put <? 1) then -1 else put).
Proof.
  intros n put N P.
  destruct (Z.ltb_spec 0 n) as [N0 | N0]; destruct (Z.ltb_spec put 1) as [P0 | P0]; cbn [Z.b2z andb].
  - assert (E : put = 0) by lia. subst put.
    change (Z.land 1 1) with 1. rewrite Z.lor_0_r.
    match goal with |- context [Z_to_bv 64 (?a mod ?m)] =>
      change (Z_to_bv 64 (a mod m)) with (Z_to_bv 64 (a mod 2 ^ 64)) end.
    rewrite Z_to_bv_mod64. reflexivity.
  - match goal with |- context [(0 - ?l) mod ?m] => change ((0 - l) mod m) with 0 end.
    rewrite Z.lor_0_l. reflexivity.
  - match goal with |- context [(0 - ?l) mod ?m] => change ((0 - l) mod m) with 0 end.
    rewrite Z.lor_0_l. reflexivity.
  - match goal with |- context [(0 - ?l) mod ?m] => change ((0 - l) mod m) with 0 end.
    rewrite Z.lor_0_l. reflexivity.
Qed.

Section GzPutsPfAU.
  Context {rc : runConstT}.

  Lemma gzsu_headAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p mode sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 48) 48 ->
    0 < p -> rw_cells psegsAUS m (p + 24) [C4 (wz mode)] -> 0 <= mode < 2 ^ 31 ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 48 \/ sp <= p) ->
    (mode <> GZFU_WRITE_MODE -> forall (m' : mem) (j : list byte) (y12 y14 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 48) ->
       rw_cells psegsAUS m' (sp - 48) (gzsu_frame j x1 x8 x9 x18 x19) ->
       evtF psegsAUS RNG Q
         (gzsu_any x1 sp x3 x4 x5 x6 x7 x8 x9 (wz p) x11 y12 (wz SHB) y14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23
            x24 x25 x26 x27 x28 x29 x30 x31 F GZSU_248 fc m')) ->
    (mode = GZFU_WRITE_MODE -> forall (m' : mem) (j : list byte) (y12 y14 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 48) ->
       rw_cells psegsAUS m' (sp - 48) (gzsu_frame j x1 x8 x9 x18 x19) ->
       evtF psegsAUS RNG Q
         (gzsu_any x1 sp x3 x4 x5 x6 x7 x8 x9 (wz p) x11 y12 (wz SHB) y14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23
            x24 x25 x26 x27 x28 x29 x30 x31 F GZSU_88 fc m')) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p mode sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD MDR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzsu_any, GZSU_88, GZSU_248, GZFU_WRITE_MODE, gzsu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; lia).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 48) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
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

  Lemma gzsu_p88AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p er ag sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (we : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 120) [C4 we] -> sx32 we = wz er -> - 2 ^ 31 <= er < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 76) [C4 (wz ag)] -> 0 <= ag < 2 ^ 31 ->
    ((er = 0 \/ ag <> 0) -> forall y12 y13 y14 : word, evtF psegsAUS RNG Q
       (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 y12 y13 y14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZSU_144 fc m)) ->
    (er <> 0 -> ag = 0 -> forall y12 y13 y14 : word, evtF psegsAUS RNG Q
       (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 y12 y13 y14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZSU_248 fc m)) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 (wz SHB) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_88 fc m).
  Proof.
    intros RNG Q p er ag sp m F fc we ra gp tp t0 t1 t2 s0 s1 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG P0 (AL & SZ & RV) (FP & FPS) CER HE ERR CAG AGR KW K0.
    unfold gzsu_any, GZSU_88, GZSU_144, GZSU_248 in *.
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

  Lemma gzsu_p144AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzsu_any (wz GZSU_164) sp gp tp t0 t1 t2 a0 a1 a0 (wz 0) (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_144 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzsu_any, GZSU_144, GZSU_164 in *.
    
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzsu_p164AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzsu_any (wz GZSU_176) sp gp tp t0 t1 t2 s0 s1 s1 a1 a2 a3 a4 a5 a6 a7 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_strlen fc m) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_164 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzsu_any, GZSU_164, GZSU_176 in *.
    
    zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzsu_p176AU : forall (RNG : footprint) (Q : machine_state -> Prop) (n sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> 0 <= n < 2 ^ 64 ->
    (2 ^ 31 <= n -> forall y10 : word, evtF psegsAUS RNG Q
       (gzsu_any ra sp gp tp t0 t1 t2 s0 (wz n) y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZSU_228 fc m)) ->
    (n < 2 ^ 31 -> evtF psegsAUS RNG Q
       (gzsu_any (wz GZSU_204) sp gp tp t0 t1 t2 s0 (wz n) s0 s2 (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F AddrAUS.f_gz_write fc m)) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_176 fc m).
  Proof.
    intros RNG Q n sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG NR KB KS.
    unfold gzsu_any, GZSU_176, GZSU_204, GZSU_228 in *.
    
    zstep. zstep. zstep.
    pose proof (Z.shiftr_div_pow2 n 31 ltac:(lia)) as EQ.
    pose proof (Z.div_mod n (2 ^ 31) ltac:(lia)) as DM.
    pose proof (Z.mod_pos_bound n (2 ^ 31) ltac:(lia)) as MB.
    set (q := Z.shiftr n 31) in *.
    assert (QR : 0 <= q < 2 ^ 64)
      by (rewrite EQ; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite <- EQ in DM. clearbody q.
    destruct (Z.eq_dec q 0) as [Q0 | Q0].
    - brF_f B0. clear B0.
      
      zstep. zstep. zstep. zstep. exact (KS ltac:(lia)).
    - brF_t B0. clear B0. exact (KB ltac:(lia) _).
  Qed.

  Lemma gzsu_p204AU : forall (RNG : footprint) (Q : machine_state -> Prop) (n put sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> 0 <= n < 2 ^ 31 -> 0 <= put < 2 ^ 31 ->
    (forall y11 y12 : word, evtF psegsAUS RNG Q
       (gzsu_any ra sp gp tp t0 t1 t2 s0 (wz n) (wz put) y11 y12 a3 a4 a5 a6 a7 s2
          (wz (if (0 <? n) && (put <? 1) then -1 else put)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZSU_248 fc m)) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 (wz n) (wz put) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_204 fc m).
  Proof.
    intros RNG Q n put sp m F fc ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG NR PR K.
    unfold gzsu_any, GZSU_204, GZSU_248 in *.
    
    zstep. zstep. zstep. zstep. zstep. rewrite (gzsu_res_word n put NR PR). zstep. exact (K _ _).
  Qed.

  Lemma gzsu_p228AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzsu_any (wz GZSU_248) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-2)) (wz AddrAUS.d_gzwrite____str__2) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_228 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzsu_any, GZSU_228, GZSU_248 in *.
    
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzsu_epiAU : forall (RNG : footprint) (Q : machine_state -> Prop) (r sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (x1 x8 x9 x18 x19 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 48) 48 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 48) -> lo + 48 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAUS m (sp - 48) (gzsu_frame j x1 x8 x9 x18 x19) ->
    - 2 ^ 31 <= r < 2 ^ 31 ->
    (stk psegsAUS m lo sp ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 (wz r) a1 a2 a3 a4 a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (gzsu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz r) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZSU_248 fc m).
  Proof.
    intros RNG Q r sp lo m F fc j x1 x8 x9 x18 x19 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8
      s9 s10 s11 t3 t4 t5 t6 RIMG RSTK MI ST LO SPH FR RR K.
    unfold gzsu_any, GZSU_248, gzsu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 48) with (sp + -48) in * by lia.
    
    zstep. rewrite (gzsu_swrap_mod r RR).
    zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzPutsPfAU.
