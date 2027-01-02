(*            (shared C5               , rules                ):                         ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (      's cut): the BOTH walk of DUA/Zd/A_diF.v (template md5         ) against the laid both
   Both/DUA/Zd/A_diStmt (        , b5's form), on the both deflateInit2_ (both listing l.95414-     , the raw windowBits
   path l.95792-     , the version check's slow path l.95836-     ). What the both code does differently: the stream's
   alignment check after its NULL test; the wrapper in s6 (li s6,1 / 2 / 0) and the zlib flag in a6; the strategy check
   (`li a7,4 ; bltu`) at + 0x140 on the zlib / gzip paths and inside the raw path, all three joining at + 0x148 (TAIL);
   the 8 -> 9 fix-up of windowBits (`bne a3,a7 ; li a3,9`) before the wrapper test; the four spills (memLevel, level,
   strategy, strm) and the shadow of pv + 80 in s5; the shadow of pv + 64 in s8, of pv + 48 in s11, s3 := 5968. The
   statement is b5's; no head is re-stated. The lemma keeps the template's name; the step comments are the both code's. *)
(*              (ASan deflate): the walk of DUA/Zd/A_diStmt's deflateInit2_ entry piece (adiA_enter) on the set-16 dsl
   ASan image in the footprint form (pc-inflate's A_iinitF recipe for the version byte's shadow check; U's
                               for the parameter cases). Two joins keep one copy of each tail: TAIL0 after the version
   string's shadow check (its fast and slow paths), TAIL after windowBits is normalised (the raw, zlib and gzip paths
   at either level). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.   (* sxb_small (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dikitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

Lemma adiA_enter_ok : adiA_enter.
Proof.
  unfold adiA_enter.
  intros RNG F fc sp lo pv Q m lv wb ml strat VER vk msg st zah zfh opq
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MSG STR ZA ZA2 ZF ZO LR WR MR SR DB VR VB VSH VOK VKR RV RVS K.
  destruct (adi_ok_facts _ _ _ _ DB) as (MLR & STRR & DLR & DWR & W15 & W8).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  (* both: the fact the inserted alignment check closes on (`strm & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DI, A_DI_RA_S, DI_SIZE, adiA_frame, adi_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH. unfold SHB in SZP, RPVS, RVS, VSH, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 176)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 176)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 176, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-176 ; the frame as 22 slots ; the 13 saves ; mv t0,a0 ; li a0,-6 ; beqz a6 *)
  zstep. carve_frame 176%nat ST. apply adi_frame_split in FR. unfold adi_slots in FR.
  (* the 13 saves one step per sentence (speed,       `do 13 zstep` took 7.5 s) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* + 0x44: auipc t1 ; ld t1,GOT ; ld s10 = SHB ; srl t1,a6,3 ; add t1,t1,s10 ; lb t1 = shadow(VER) *)
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegs mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegs mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegs mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegs mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (A_flag.sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  (* TAIL0: from + 0x60 (after the shadow check of version[0]) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL0 : forall t1' t2' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) t1' t2' x8 x9 (Z_to_bv 64 (-6)) (Z_to_bv 64 lv)
                 (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 VER) (Z_to_bv 64 112)
                 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2147450880) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateInit2_ + 0x60)) fc None M0 (seg_rom psegs)))
  end.
  { intros t1' t2'.
    (* + 0x60: li t1,112 ; bne a7,t1 ; lbu a6 = '1' ; li a7,49 ; bne ; li a0,-2 ; beqz t0 *)
    zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
    (* + 0x7c: and a6,t0,7 ; bnez -> unimp *)
    zstep. zstep. brF_f KTa. clear KTa.
    (* + 0x84: add s0,t0,48 ; srl s11 ; add s11 ; lbu shadow(pv + 48) ; bnez ; sd zero -> msg *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.
    (* + 0x9c: add s1,t0,64 ; srl s8 ; add s8 ; lbu shadow(pv + 64) ; bnez ; ld a6 = zalloc ; bnez a6 (taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. brF_t K2. clear K2.
    (* + 0xe4: add a6,t0,72 ; srl a7 ; add a7 ; lbu t1 = shadow(pv + 72) ; bnez ; ld t1 = zfree ; bnez t1 (taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K3. clear K3.
    (* + 0x114: li a6,-1 *)
    zstep.
    (* TAIL: from + 0x148 (windowBits normalised, the strategy checked; f = 1 iff the zlib wrapper) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL : forall (f : Z) (a7' : word), (f = 0 \/ f = 1) -> (Deflate.di_wb wb = 8 -> f = 1) ->
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -176)) x3 x4 (Z_to_bv 64 pv) (Z_to_bv 64 zfh) t2' (Z_to_bv 64 (pv + 48))
                   (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (Deflate.di_level lv)) (Z_to_bv 64 8)
                   (Z_to_bv 64 (Deflate.di_wb wb)) (Z_to_bv 64 ml) (Z_to_bv 64 strat) (Z_to_bv 64 f) a7'
                   x18 x19 x20 x21 (Z_to_bv 64 (Deflate.di_wrap wb)) x23 (Z_to_bv 64 (SVP + 8)) x25
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 6)) x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAU.f_deflateInit2_ + 0x148)) fc None M1 (seg_rom psegs)))
    end.
    { intros f a7' FV F8.
      (* + 0x148: li a7,9 ; bltu a7,a1 ; li a7,8 ; bne a2,a7 *)
      zstep. zstep. brF_f K4. clear K4. zstep. zstep. if_false.
      (* addw a2,a4,-10 ; li a7,-9 ; bltu a2,a7 *)
      zstep. rewrite swrap_id32 by lia. zstep. zstep. brF_f K5. clear K5.
      (* and a2,a3,-8 ; li a7,8 ; bne a2,a7 *)
      zstep. zstep. zstep. rewrite (land_m8 _ DWR). if_false.
      (* + 0x170: add a2,a3,-8 ; snez ; or a2,a2,a6 ; bne a3,a7 (-> + 0x184) ; li a3,9 ; beqz a2: windowBits 8
         needs the zlib wrapper, and is raised to 9 *)
      destruct (Z.eq_dec (Deflate.di_wb wb) 8) as [E8|E8].
      - assert (W9 : adi_wb9 (Deflate.di_wb wb) = 9) by (unfold adi_wb9; rewrite E8; reflexivity).
        rewrite W9 in K. rewrite (F8 E8).
        zstep. zstep. zstep.
        replace (Z.b2z (0 <? Deflate.di_wb wb + -8)) with 0 by (rewrite E8; reflexivity).
        zstep. brF_f KW. clear KW. zstep. zstep. if_false.
        (* + 0x188: lbu a0,0(s8) = shadow(pv + 64) ; bnez ; the spills sd a4,56 / a1,48 / a5,40 / t0,64 ;
           add s4,t0,80 ; srl s5 ; add s5 ; lbu shadow(pv + 80) ; bnez ; mv s7,a3 ; ld a3 = zalloc ; ld a0 = opaque ;
           lui ; addw s3 = 5968 ; li a1,1 ; mv a2,s3 ; jalr a3 *)
        sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
        do 8 zstep. rewrite ret_pc_even by lia.
        replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
          by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
          by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880)
          by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          assert (SZP1 : shz0 psegs mm pv 112)
            by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
                unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
          assert (RT1 : rt_cellsA mm)
            by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
                intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
        end.
        eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
      - assert (W9 : adi_wb9 (Deflate.di_wb wb) = Deflate.di_wb wb)
          by (unfold adi_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); [contradiction | reflexivity]).
        rewrite W9 in K.
        zstep. zstep. zstep.
        replace (Z.b2z (0 <? Deflate.di_wb wb + -8)) with 1
          by (destruct (Z.ltb_spec 0 (Deflate.di_wb wb + -8)); [reflexivity | lia]).
        zstep. brF_t KW. clear KW.
        (* speed (    ;          ): the two cases of FV run in step with `all:`, one step per sentence (the port's single
           `destruct FV ..; ..` sentence took 6.4 s); the tactics and their order are the original's *)
        destruct FV as [-> | ->].
        all: zstep. all: if_false.
        all: sh_rd SZP 8. all: zstep. all: zstep. all: if_false. all: zstep. all: zstep. all: zstep. all: zstep.
        all: zstep. all: zstep. all: zstep. all: sh_atx ESVP SVP pv (pv + 80) 10. all: sh_rd SZP 10. all: zstep. all: zstep.
        all: if_false.
        all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
        all: rewrite ret_pc_even by lia.
        all: replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
            by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        all: replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
            by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        all: replace (SVP + 6) with (Z.shiftr (pv + 48) 3 + 2147450880)
            by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
        all: (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (SZP1 : shz0 psegs mm pv 112)
               by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
                   unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
             assert (RT1 : rt_cellsA mm)
               by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
                   intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
           end).
        all: eapply K; first [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]. }
    (* the level and windowBits cases (U's init2_seg0) *)
    unfold Deflate.di_level, Deflate.di_wrap, Deflate.di_wb, ZIface.Z_DEFAULT_COMPRESSION in TAIL, DLR, DWR, W8.
    destruct (Z.eq_dec lv (-1)) as [->|L1].
    - (* Z_DEFAULT_COMPRESSION: bne not taken ; li a1,6 *)
      zstep. if_false. zstep.
      rewrite Z.eqb_refl in TAIL, DLR. cbv beta iota in TAIL, DLR.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      + (* wb < 0, raw: bltz taken ; li a6,-15 ; bltu (not taken) ; li a6,0 ; li s6,0 ; negw ; li a7,4 ; bgeu (taken) *)
        zstep. brF_t K7. clear K7.
        zstep. zstep. brF_f K8. clear K8. zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep. brF_t K9. clear K9.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
        eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
      + (* wb >= 0: bltz not taken ; li a6,1 ; li a7,16 ; li s6,1 ; bltu a3,a7 *)
        zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        * (* wb > 15, gzip: bltu not taken ; li a6,0 ; addw a3,-16 ; li s6,2 ; li a7,4 ; bltu (not taken) *)
          brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
        * (* zlib: bltu taken (-> + 0x140) ; li a7,4 ; bltu (not taken) *)
          brF_t K8. clear K8. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [right; reflexivity | intros; reflexivity].
    - zstep. brF_t K6. clear K6.
      rewrite (proj2 (Z.eqb_neq lv (-1)) L1) in TAIL, DLR. cbv beta iota in TAIL, DLR.
      destruct (Z_lt_le_dec wb 0) as [WN|WP].
      + zstep. brF_t K7. clear K7.
        zstep. zstep. brF_f K8. clear K8. zstep. zstep. zstep. rewrite negw_small by lia. zstep. zstep. brF_t K9. clear K9.
        rewrite (proj2 (Z.ltb_lt wb 0) WN) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
        eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
      + zstep. brF_f K7. clear K7. zstep. zstep. zstep. zstep.
        destruct (Z_lt_le_dec 15 wb) as [WG|WL].
        * brF_f K8. clear K8. zstep. zstep. rewrite swrap_id32 by lia. zstep. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [left; reflexivity | intros E; specialize (W8 E); lia].
        * brF_t K8. clear K8. zstep. zstep. brF_f K9. clear K9.
          rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in TAIL, DWR, W8. cbv beta iota in TAIL, DWR, W8.
          eapply TAIL; [right; reflexivity | intros; reflexivity]. }
  (* the shadow byte of version[0]: 0 falls through; else the slow path (andi t2,a6,7 ; blt t2,t1) comes back *)
  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false. apply TAIL0.
  - zstep. brF_t K0. clear K0. zstep.
    zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    apply TAIL0.
Qed.

End Walk.
