(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan arm 12's DCOPY, layer A): A_dcStmt.adcA_ok, deflateCopy's success piece.
   zlib 1.4 (                 ;                  ): the seven cuts of A_dcOkStmt (walked in A_dcOk1F .. A_dcOk7F)
   chained. The 1.3.1 text walked the piece in one lemma (four whole-buffer memcpys); it is kept in s3/aside. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcOkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk1F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk3F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk4F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk5F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk6F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcOk7F.
Import ListNotations.
Open Scope Z_scope.

Section Walk.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma adcA_ok_ok : adcA_ok.
Proof.
  unfold adcA_ok.
  intros RNG F fc sp lo pv pd S NS Q m za zf opq W P HH B c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 pdj
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    HS HM MI SZW NC PDC K.
  eapply (A_dcOk1F.adcA_ok1_ok MCR);
    [exact HS | exact HM | apply munch_refl | apply wmono_refl | exact MI | exact SZW | exact NC | exact PDC |].
  intros m1 t0_1 t1_1 t2_1 a1_1 a2_1 a3_1 a4_1 a5_1 a6_1 a7_1 t3_1 t4_1 t5_1 t6_1
    MU1 WM1 MI1 SZW1 NC1 PDC1.
  eapply (A_dcOk2F.adcA_ok2_ok MCR);
    [exact HS | exact HM | exact MU1 | exact WM1 | exact MI1 | exact SZW1 | exact NC1 | exact PDC1 |].
  intros m2 t0_2 t1_2 t2_2 a1_2 a2_2 a3_2 a4_2 a5_2 a6_2 a7_2 t3_2 t4_2 t5_2 t6_2
    MU2 WM2 MI2 SZW2 NC2 PDC2 WR2.
  eapply (A_dcOk3F.adcA_ok3_ok MCR);
    [exact HS | exact HM | exact MU2 | exact WM2 | exact MI2 | exact SZW2 | exact NC2 | exact PDC2 | exact WR2 |].
  intros m3 t0_3 t1_3 t2_3 a1_3 a2_3 a3_3 a4_3 a5_3 a6_3 a7_3 t3_3 t4_3 t5_3 t6_3
    MU3 WM3 MI3 SZW3 NC3 PDC3 WR3 PR3.
  eapply (A_dcOk4F.adcA_ok4_ok MCR);
    [exact HS | exact HM | exact MU3 | exact WM3 | exact MI3 | exact SZW3 | exact NC3 | exact PDC3 | exact WR3 | exact PR3 |].
  intros m4 t0_4 t1_4 t2_4 a1_4 a2_4 a3_4 a4_4 a5_4 a6_4 a7_4 t3_4 t4_4 t5_4 t6_4
    MU4 WM4 MI4 SZW4 NC4 PDC4 WR4 PR4 HR4.
  eapply (A_dcOk5F.adcA_ok5_ok MCR);
    [exact HS | exact HM | exact MU4 | exact WM4 | exact MI4 | exact SZW4 | exact NC4 | exact PDC4 | exact WR4 | exact PR4 | exact HR4 |].
  intros m5 t0_5 t1_5 t2_5 a1_5 a2_5 a3_5 a4_5 a5_5 a6_5 a7_5 t3_5 t4_5 t5_5 t6_5
    MU5 WM5 MI5 SZW5 NC5 PDC5 WR5 PR5 HR5 BR5.
  eapply (A_dcOk6F.adcA_ok6_ok MCR);
    [exact HS | exact HM | exact MU5 | exact WM5 | exact MI5 | exact SZW5 | exact NC5 | exact PDC5 | exact WR5 | exact PR5 | exact HR5 | exact BR5 |].
  intros m6 t0_6 t1_6 t2_6 a1_6 a2_6 a3_6 a4_6 a5_6 a6_6 a7_6 t3_6 t4_6 t5_6 t6_6
    MU6 WM6 MI6 SZW6 NC6 PDC6 WR6 PR6 HR6 BR6.
  eapply (A_dcOk7F.adcA_ok7_ok);
    [exact HS | exact HM | exact MU6 | exact WM6 | exact MI6 | exact SZW6 | exact NC6 | exact PDC6 | exact WR6 | exact PR6 | exact HR6 | exact BR6 |].
  intros m7 t0_7 t1_7 t2_7 a1_7 a2_7 a3_7 a4_7 a5_7 a6_7 a7_7 t3_7 t4_7 t5_7 t6_7
    MU7 WM7 MI7 RT7 ST7 SZW7 NC7 PDC7 WR7 PR7 HR7 BR7.
  eapply K; [exact MU7 | exact WM7 | exact MI7 | exact RT7 | exact ST7 | exact SZW7 | | exact PDC7 | exact WR7
            | exact PR7 | exact HR7 | exact BR7].
  replace (dc_copy c pd NS W P HH B) with (dc_set c pd B (B + (c_po c - c_pb c)) W P HH (NS + 212) (NS + 2504) (NS + 2748) (B + c_lb c))
    by (unfold dc_copy; f_equal; lia).
  exact NC7.
Qed.

End Walk.
