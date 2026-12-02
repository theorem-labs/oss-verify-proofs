(* The walk on the deflateCopy code: a 192-byte frame (eleven slots); the source's alignment check after its NULL test
   and the state's after its NULL test (`and ..,7 ; bnez` to a trap; adcA_geo / adcA_sgeo give pv mod 8 = 0 and
   S mod 8 = 0); zalloc / zfree / state read through s8 / s2 / a2 with the shadows in s5 / s9 / a4; the status
   accepted at + 0x164 (TAIL); dest spilled to slot 80 and the source to slot 48, the opaque through s3 = pv + 80 (its
   shadow in s7), S in s4. *)
(* The piece A_dcStmt.adcA_enter of deflateCopy's walks: the prologue, dest <> NULL, deflateStateCheck on the source,
   the spills of dest and source, on to the SOURCE's zalloc for the state. No memcpy in this piece. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (* speed: the fast lia front end, as the ASan twin *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* speed: the store walker's array-size rewrites in the side goal only (was: in the whole context) *)
Local Ltac simpl_arr_sizes ::= rewrite ?u32s_length, ?u64s_length, ?upd_length.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.

Section Walk.
Context {rc : runConstT}.

  (** one stage of the proof below, stated over the facts it uses, so that the final proof term stays small *)
  Lemma adcA_enter_tail :
    forall (RNG : footprint),
    forall (F : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (sp lo pv pd S : Z),
    forall (Q : forall _ : machine_state, Prop),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (za zf opq : Z),
    forall (z0 z1 : list (bv 8)),
    forall (c : dcs),
    forall (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : bv 64),
    forall (LO : Z.le (Z.add (Z.add lo 192) 4096) sp),
    forall (SP16 : eq (Z.modulo sp 16) 0),
    forall (SPH : Z.le sp (Z.pow 2 47)),
    forall (SPL : Z.le 17594333495296 (Z.sub (Z.add sp (-192)) 4096)),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVM : or (and (Z.le 0 pv) (Z.le (Z.add pv 112) 2147450880)) (and (Z.le 17594333495296 pv) (Z.le (Z.add pv 112) (Z.pow 2 47)))),
    forall (PVA : or (Z.le (Z.add pv 112) lo) (Z.le sp pv)),
    forall (PI : Z.le 6533120 pv),
    forall (PD0 : Z.lt 0 pd),
    forall (PD8 : eq (Z.modulo pd 8) 0),
    forall (PDM : or (and (Z.le 0 pd) (Z.le (Z.add pd 112) 2147450880)) (and (Z.le 17594333495296 pd) (Z.le (Z.add pd 112) (Z.pow 2 47)))),
    forall (PDA : id (or (Z.le (Z.add pd 112) lo) (Z.le sp pd))),
    forall (PDI : Z.le 6533120 pd),
    forall (PPD : id (or (Z.le (Z.add pd 112) pv) (Z.le (Z.add pv 112) pd))),
    forall (LI : Z.le 6533120 lo),
    forall (S0 : Z.lt 0 S),
    forall (S8 : eq (Z.modulo S 8) 0),
    forall (SM : or (and (Z.le 0 S) (Z.le (Z.add S 5968) 2147450880)) (and (Z.le 17594333495296 S) (Z.le (Z.add S 5968) (Z.pow 2 47)))),
    forall (SA : or (Z.le (Z.add S 5968) lo) (Z.le sp S)),
    forall (SI : Z.le 6533120 S),
    forall (SPV : id (or (Z.le (Z.add pv 112) S) (Z.le (Z.add S 5968) pv))),
    forall (SPD : id (or (Z.le (Z.add pd 112) S) (Z.le (Z.add S 5968) pd))),
    forall (RIMG : rng RNG 65536 (Z.sub 6533120 65536)),
    forall (RSTK : rng RNG (Z.sub (Z.add sp (-192)) 4096) (Z.add 192 4096)),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RPD : rng RNG pd 112),
    forall (RPDS : rng RNG (shadow_of pd) 14),
    forall (WPV : CalleeF6a.win_shad_rng RNG pv 112),
    forall (WPD : CalleeF6a.win_shad_rng RNG pd 112),
    forall (RS : rng RNG S 16),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 2),
    forall (m0 : forall _ : bv 64, option (bv 8)),
    forall (MI : mem_inv psegs m0),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (ZST : rw_cells psegs m0 (Z.add pv 56) (cons (C8 (Z_to_bv 64 S)) nil)),
    forall (ZZA : rw_cells psegs m0 (Z.add pv 64) (cons (C8 (Z_to_bv 64 za)) nil)),
    forall (ZZF : rw_cells psegs m0 (Z.add pv 72) (cons (C8 (Z_to_bv 64 zf)) nil)),
    forall (ZOP : rw_cells psegs m0 (Z.add pv 80) (cons (C8 (Z_to_bv 64 opq)) nil)),
    forall (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (CST : eq (c_strm c) pv),
    forall (CSO : adc_status_ok (c_st c)),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 2)),
    forall (ZA : and (Z.lt 0 za) (Z.lt za (Z.pow 2 64))),
    forall (ZA2 : eq (Z.modulo za 2) 0),
    forall (ZF : and (Z.lt 0 zf) (Z.lt zf (Z.pow 2 64))),
    forall (ZO : and (Z.le 0 opq) (Z.lt opq (Z.pow 2 64))),
    forall (K : forall (m' : forall _ : bv 64, option (bv 8)) (j0 j8 j16 j24 j32 j40 j56 j64 j72 : list (bv 8)) (a4 a5 a6 : bv 64) (_ : munch (cons (pair (Z.add sp (-192)) sp) nil) m m') (_ : wmono psegs m m') (_ : mem_inv psegs m') (_ : RtCellsA.rt_cellsA m') (_ : stk psegs m' lo (Z.add sp (-192))) (_ : rw_cells psegs m' (Z.add sp (-192)) (cons (CB 8 j0) (cons (CB 8 j8) (cons (CB 8 j16) (cons (CB 8 j24) (cons (CB 8 j32) (cons (CB 8 j40) (cons (C8 (Z_to_bv 64 pv)) (cons (CB 8 j56) (cons (CB 8 j64) (cons (CB 8 j72) (cons (C8 (Z_to_bv 64 pd)) (cons (C8 x27) (cons (C8 x26) (cons (C8 x25) (cons (C8 x24) (cons (C8 x23) (cons (C8 x22) (cons (C8 x21) (cons (C8 x20) (cons (C8 x19) (cons (C8 x18) (cons (C8 x9) (cons (C8 x8) (cons (C8 x1) nil))))))))))))))))))))))))), evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (Z.add OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy 428)) (Z_to_bv 64 (Z.add sp (-192))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2147450880) (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 5968) (Z_to_bv 64 za) a4 a5 a6 x17 (Z_to_bv 64 (Z.add pv 72)) (Z_to_bv 64 (Z.add pv 80)) (Z_to_bv 64 S) (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 64) 3) 2147450880)) x22 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 80) 3) 2147450880)) (Z_to_bv 64 (Z.add pv 64)) (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 72) 3) 2147450880)) x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 za) fc None m' (seg_rom psegs))),
    forall (PV7 : eq (Z.land pv 7) 0),
    forall (S7 : eq (Z.land S 7) 0),
    forall (GOT : rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 (cons (C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) nil)),
    forall (SHV : rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address (cons (C8 (Z_to_bv 64 2147450880)) nil)),
    forall (LO0 : Z.le 0 lo),
    forall (PVR : and (Z.lt 0 pv) (Z.le (Z.add pv 112) (Z.pow 2 47))),
    forall (SR : and (Z.lt 0 S) (Z.le (Z.add S 5968) (Z.pow 2 47))),
    forall (RSTK' : rng RNG (Z.add sp (-192)) 192),
    forall (SC0 : rw_cells psegs m0 S (cons (C8 (Z_to_bv 64 pv)) nil)),
    forall (SC8 : rw_cells psegs m0 (Z.add S 8) (cons (C4 (Z_to_bv 64 (c_st c))) nil)),
    forall (ESVP : id (eq SVP (Z.add (Z.shiftr pv 3) 2147450880))),
    forall (ESVS : id (eq SVS (Z.add (Z.shiftr S 3) 2147450880))),
    forall (SPB : and (Z.le 2147450880 SVP) (Z.le (Z.add SVP 14) 17594333495296)),
    forall (SSB : and (Z.le 2147450880 SVS) (Z.le (Z.add SVS 2) 17594333495296)),
    forall (HN14 : eq (Z.of_nat (length (repeat (Z_to_bv 8 0) 14))) 14),
    forall (HN2 : eq (Z.of_nat (length (repeat (Z_to_bv 8 0) 2))) 2),
    forall (MU : munch (cons (pair (Z.add sp (-192)) sp) nil) m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (Z.add sp (-192))),
    forall (junk : list (bv 8)),
    forall (FR : rw_cells psegs m0 (Z.add sp (-192)) (cons (CB 8 (A_diStmt.sl junk 0 8)) (cons (CB 8 (A_diStmt.sl junk 8 8)) (cons (CB 8 (A_diStmt.sl junk 16 8)) (cons (CB 8 (A_diStmt.sl junk 24 8)) (cons (CB 8 (A_diStmt.sl junk 32 8)) (cons (CB 8 (A_diStmt.sl junk 40 8)) (cons (CB 8 (A_diStmt.sl junk 48 8)) (cons (CB 8 (A_diStmt.sl junk 56 8)) (cons (CB 8 (A_diStmt.sl junk 64 8)) (cons (CB 8 (A_diStmt.sl junk 72 8)) (cons (CB 8 (A_diStmt.sl junk 80 8)) (cons (C8 x27) (cons (C8 x26) (cons (C8 x25) (cons (C8 x24) (cons (C8 x23) (cons (C8 x22) (cons (C8 x21) (cons (C8 x20) (cons (C8 x19) (cons (C8 x18) (cons (C8 x9) (cons (C8 x8) (cons (C8 x1) nil))))))))))))))))))))))))),
    forall (RD : eq (ov_read_bytes psegs m0 (wa (Z.add SVP 8)) 1) (Some (cons (Z_to_bv 8 0) nil))),
    forall (RD0 : eq (ov_read_bytes psegs m0 (wa (Z.add SVP 9)) 1) (Some (cons (Z_to_bv 8 0) nil))),
    forall (RD1 : eq (ov_read_bytes psegs m0 (wa (Z.add SVP 7)) 1) (Some (cons (Z_to_bv 8 0) nil))),
    forall (RD2 : eq (ov_read_bytes psegs m0 (wa (Z.add SVS 0)) 1) (Some (cons (Z_to_bv 8 0) nil))),
    forall (RD3 : eq (ov_read_bytes psegs m0 (wa (Z.add SVS 1)) 1) (Some (cons (Z_to_bv 8 0) nil))),
    forall (STR : and (Z.le (Z.opp (Z.pow 2 31)) (c_st c)) (Z.lt (c_st c) (Z.pow 2 31))),
    forall a5' a6' : bv 64, evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 (Z.add sp (-192))) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2147450880) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.add pv 56)) (Z_to_bv 64 (c_st c)) (Z_to_bv 64 (Z.add SVP 7)) a5' a6' x17 (Z_to_bv 64 (Z.add pv 72)) x19 (Z_to_bv 64 pd) (Z_to_bv 64 (Z.add SVP 8)) x22 x23 (Z_to_bv 64 (Z.add pv 64)) (Z_to_bv 64 (Z.add SVP 9)) x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (Z.add OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy 356)) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S Q m za zf opq z0 z1 c x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PPD LI S0 S8 SM SA SI SPV SPD RIMG RSTK RPV SVP RPVS RPD RPDS WPV WPD RS SVS RSS m0 MI RT ZST ZZA ZZF ZOP SZP CST CSO SZS ZA ZA2 ZF ZO K PV7 S7 GOT SHV LO0 PVR SR RSTK' SC0 SC8 ESVP ESVS SPB SSB HN14 HN2 MU WM ST junk FR RD RD0 RD1 RD2 RD3 STR.
  intros a5' a6'.
  (* + 0x164: lbu a0,0(a4) = shadow(pv + 56) ; bnez ; lbu a0,0(s5) = shadow(pv + 64) ; bnez ; sd s4,80(sp) *)
  sh_rd SZP 7. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false. zstep.
  (* add s3,a1,80 ; srl s7,s3,3 ; add s7,s7,s1 ; lbu shadow(pv + 80) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  (* ld a3,0(s8) = zalloc ; ld a0,0(s3) = opaque ; sd a1,48(sp) ; ld s4,56(a1) = S ; lui a1,1 ; addw a2,a1,1872 ;
     li a1,1 ; jalr a3 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite ret_pc_even by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 64) 8.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : rt_cellsA mm)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR].
  Qed.

(* CUT-INSERT *)
Lemma adcA_enter_ok : adcA_enter.
Proof.
  unfold adcA_enter.
  intros RNG F fc sp lo pv pd S Q m za zf opq z0 z1 c
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO SGEO FP RS RSS ST MI RT ZS SZP SC CST CSO SZS ZA ZA2 ZF ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (S0 & S8 & SM & SA & SI & SPV & SPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  (* both: the facts the two inserted alignment checks close on (`source & 7`, `S & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DC, A_DC_RA_S, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, PDM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (RSTK' : rng RNG (sp - 192) 192) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the cells field by field *)
  apply zs_cellsA_split in ZS. destruct ZS as (_ & ZST & ZZA & ZZF & ZOP & _).
  pose proof (dc_cells_hd m S c SC) as (SC0 & SC8). rewrite CST in SC0.
  clear SC.
  (* the shadow reads *)
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 16) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (16 / 8)) with 2%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K |- *.
  unfold SHB in SZP, SZS, RPVS, RSS, K, SHV |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= SVS /\ SVS + 2 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS; clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
  pose proof (munch_refl [(sp - 192, sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-192 ; the frame as 24 slots ; the 13 saves ; mv s4,a0 ; li a0,-2 ; beqz s4 *)
  (* speed: hide the four big geometry facts the walk never reads; one zstep per sentence *)
  hide PDA. hide PPD. hide SPV. hide SPD.
  zstep. carve_frame 192%nat ST. apply adc_frame_split in FR. unfold adc_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* auipc a2 ; ld a2,GOT ; ld s1 = SHB ; beqz a1 *)
  zstep. zstep. zstep. zstep. brF_f K1. clear K1.
  (* both: and a2,a1,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTa. clear KTa.
  (* add s8,a1,64 ; srl s5 ; add s5,s5,s1 ; lbu shadow(pv + 64) ; bnez ; ld a2 = zalloc ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
  zstep. zstep. brF_f K2. clear K2.
  (* add s2,a1,72 ; srl s9 ; add s9 ; lbu shadow(pv + 72) ; bnez ; ld a2 = zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
  zstep. zstep. brF_f K3. clear K3.
  (* add a2,a1,56 ; srl a4 ; add a4 ; lbu shadow(pv + 56) ; bnez ; ld a3 = S ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  zstep. zstep. brF_f K4. clear K4.
  (* both: and a5,a3,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTb. clear KTb.
  (* srl a5,a3,3 ; add a5 ; lbu shadow(S) ; bnez ; ld a5 = S->strm ; beq a5,a1 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. if_true.
  (* + 0x12c: add a3,a3,8 ; srl a5 ; add a5 ; lb shadow(S + 8) ; bnez ; lw a3 = status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false.
  assert (STR : -2^31 <= c_st c < 2^31) by (unfold adc_status_ok in CSO; cbn in CSO; lia).
  zstep. rewrite (Stdio_pure.sx32_small (c_st c)) by lia.
  (* TAIL: from + 0x164 (the status accepted) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -192)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2147450880) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (c_st c)) (Z_to_bv 64 (SVP + 7)) a5' a6' x17
                 (Z_to_bv 64 (pv + 72)) x19 (Z_to_bv 64 pd) (Z_to_bv 64 (SVP + 8)) x22 x23 (Z_to_bv 64 (pv + 64))
                 (Z_to_bv 64 (SVP + 9)) x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy + 0x164)) fc None M0 (seg_rom psegs)))
  end.
  2: { unfold adc_status_ok in CSO. cbn [In] in CSO.
       destruct CSO as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; rewrite <- E in *.
       (* 42: out of the bitmask's range ; li a5,42 ; beq (taken) *)
       1: { zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply TAIL. }
       (* 666: out of range, not 42, is 666 ; j *)
       7: { zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply TAIL. }
       (* 57 .. 113: the rodata bitmask has the bit set *)
       all: zstep; zstep; zstep; if_false; zstep; zstep; zstep; zstep; zstep; if_false; apply TAIL. }
  (* CUT1-BEGIN *)
  exact (adcA_enter_tail RNG F fc sp lo pv pd S Q m za zf opq z0 z1 c x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI PD0 PD8 PDM PDA PDI PPD LI S0 S8 SM SA SI SPV SPD RIMG RSTK RPV SVP RPVS RPD RPDS WPV WPD RS SVS RSS m0 MI RT ZST ZZA ZZF ZOP SZP CST CSO SZS ZA ZA2 ZF ZO K PV7 S7 GOT SHV LO0 PVR SR RSTK' SC0 SC8 ESVP ESVS SPB SSB HN14 HN2 MU WM ST junk FR RD RD0 RD1 RD2 RD3 STR).
  (* CUT1-END *)
Qed.

End Walk.
