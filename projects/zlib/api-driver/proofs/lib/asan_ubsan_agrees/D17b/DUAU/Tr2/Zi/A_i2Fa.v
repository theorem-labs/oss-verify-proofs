(*           EDITS (             AU edition by the Both route,                   ):      speed, proof only: the ten prologue saves one zstep per sentence *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2Fa.v (mmap-port (               ),           ; ZI-12, unit-d's twelve): the both
   RE-WALK of DUA/Zi/A_i2Fa.v: ai2A_enter_ok, ai2A_za0_ok, ai2A_zf_ok, ai2A_ir_ok, the statements of the laid
   Both/DUA/Zi/A_i2Stmt (        ) on the both inflateInit2_ (       , B l.112663-      ). What the both code does
   differently from the ASan walk:
   - the frame is 80 bytes with ten saves (ra, s0 .. s8; no s9 .. s11) and the epilogue is at + 0x1fc
     (`mv a0,s4`, the ten restores, `add sp,sp,80`, `ret`);
   - the version byte's shadow slow path is `and a5,a2,7 ; blt a5,a4` (+ 0x230), back to + 0x50;
   - one UBSan trap check more: `and a2,a0,7 ; bnez -> unimp` (strm 8-aligned), closed by `Z.land pv 7 = 0`;
   - the zalloc call is `mv s4,a1 ; ld a3 ; ld a0 ; lui a1,2 ; addw s2,a1,-1016 ; li a1,1 ; mv a2,s2 ; jalr a3`, with
     s6 / s7 = the shadow addresses of pv + 72 / pv + 80 and s8 = pv;
   - the result is kept in s4: Z_MEM_ERROR (+ 0x1f0), Z_OK (+ 0x1f8), the code inflateReset2 gave (+ 0x1d8 path). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Fk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(** the shared epilogue from + 0x1fc: mv a0,s4 ; the ten restores ; add sp,sp,80 ; ret *)
Local Ltac i2_ret FR ST sp := zstep; do 11 zstep; release_frame FR ST sp; zstep; apply evtF_done.

Section Walk.
Context {rc : runConstT}.

Lemma ai2A_enter_ok : ai2A_enter.
Proof.
  unfold ai2A_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st zah zfh opq w
    x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZA ZA2 ZF ZO VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_I2, A_I2_RA_ZA, II_STATE_SIZE, ai2A_frame, aii_strm in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  unfold shz0 in SZP. rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl) in SZP.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH. unfold SHB in SZP, RPVS, RVS, VSH, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4320)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 4320)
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
  (* PROLOGUE: the frame, the ten saves ; li s4,-6 ; beqz a2 (version <> NULL) *)
  pose proof (munch_refl [(sp - 80, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 80%nat ST.
  (*                speed: the ten saves, one zstep per sentence *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. brF_f K0. clear K0.
  (* auipc a4 ; ld a4 (GOT) ; ld s5 = SHB ; srl a4,a2,3 ; add a4,a4,s5 ; lb a4 = shadow(VER) *)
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
  zstep. rewrite (sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  (* bnez a4: vk = 0 falls through; otherwise the slow path (+ 0x230: and a5,a2,7 ; blt a5,a4) comes back *)
  destruct VOK as [V0|(V1 & V2)].
  1: (subst vk; zstep; if_false).
  2: (zstep; brF_t K0; clear K0; zstep; zstep;
      replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8;
      brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia); clear K0).
  (* li a4,112 ; bne a3,a4 ; lbu a2 = '1' ; li a3,49 ; bne ; beqz a0 ; both: and a2,a0,7 ; bnez -> unimp *)
  all: (zstep; zstep; if_false; zstep; zstep; zstep; if_false; zstep; brF_f K1; clear K1;
        zstep; zstep; brF_f K1; clear K1).
  (* add a2,a0,48 ; srl a3 ; add a3 ; lbu shadow(pv + 48) ; bnez ; sd zero,48(a0) (msg := NULL) *)
  all: (zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_false; zstep).
  (* add a2,a0,64 ; srl a3 ; add a3 ; lbu a4 = shadow(pv + 64) ; bnez ; ld a4 = zalloc ; add s0,a0,80 ;
     bnez a4 (taken: the hooks are set) *)
  all: (zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 64) 8; sh_rd SZP 8; zstep; zstep; if_false;
        zstep; zstep; zstep; brF_t K2; clear K2).
  (* + 0xd0: add s1,a0,72 ; srl s6 ; add s6 ; lbu a4 = shadow(pv + 72) ; bnez ; ld a4 = zfree ; bnez a4 (taken) *)
  all: (zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 72) 9; sh_rd SZP 9; zstep; zstep; if_false;
        zstep; zstep; brF_t K3; clear K3).
  (* + 0x100: lbu a3,0(a3) (shadow(pv + 64) again) ; bnez ; mv s8,a0 ; srl s7,s0,3 ; add s7 ;
     lbu a0 = shadow(pv + 80) ; bnez *)
  all: (zstep; zstep; if_false; zstep;
        zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false).
  (* mv s4,a1 ; ld a3 = zalloc ; ld a0 = opaque ; lui a1,2 ; addw s2,a1,-1016 (7176) ; li a1,1 ; mv a2,s2 ;
     jalr a3 *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite ret_pc_even by lia).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZP1 := fresh "SZP1" in let RT1 := fresh "RT1" in
         assert (SZP1 : shz0 psegs mm pv 112)
           by (unfold shz0; rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
           by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia);
         try replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         try replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]
       end.
Qed.

Lemma ai2A_za0_ok : ai2A_za0.
Proof.
  unfold ai2A_za0.
  intros RNG F fc sp lo pv Q m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I2_RA_ZA, ai2A_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  (* beqz a0 (taken) ; + 0x1f0: li s4,-4 ; j + 0x1fc ; then the epilogue *)
  zstep. if_true. zstep. zstep.
  i2_ret FR ST sp.
  replace (sp - 80 + 80) with sp by lia. apply K. exact ST.
Qed.

Lemma ai2A_zf_ok : ai2A_zf.
Proof.
  unfold ai2A_zf.
  intros RNG F fc sp lo pv rcv Q m sv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR SC SZP K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I2_RA_ZF, ai2A_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP. rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl) in SZP.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS |- *. unfold SHB in SZP, RPVS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  pose proof (munch_refl [(pv + 56, pv + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* + 0x1d8: lbu a0 = shadow(pv + 56) via s8 ; bnez ; sd zero,0(s2) (strm->state := NULL) ; j + 0x1fc ;
     then the epilogue *)
  replace (Z.shiftr (pv + 56) 3 + 2147450880) with (SVP + 7)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; symmetry; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep.
  i2_ret FR ST sp.
  replace (sp - 80 + 80) with sp by lia.
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    apply K; [exact MU | exact WM | exact MI | exact ST | exact SC
             | unfold shz0; rewrite (nshz_al8 pv 112 PV0 PV8 eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP ] end.
Qed.

Lemma ai2A_ir_ok : ai2A_ir.
Proof.
  unfold ai2A_ir.
  intros RNG F fc sp lo pv Q m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I2_RA_IR, ai2A_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  (* beqz a0 (taken) ; + 0x1f8: li s4,0 ; then the epilogue *)
  zstep. if_true. zstep.
  i2_ret FR ST sp.
  replace (sp - 80 + 80) with sp by lia. apply K. exact ST.
Qed.
End Walk.
