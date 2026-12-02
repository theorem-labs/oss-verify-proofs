(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files):        's recipe (                 with                , md5         ) run on the P fa file ZdInitBadP, its
   ranges located by content and its names converted by        's zdp_conv substitutions (                ).
          's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at zlib's own hooks;          ): deflateInit2_'s refused parameters (Deflate.di_bad =
   true) on the stream compress2 hands it (zalloc = zfree = opaque = 0, the rest junk).             's
   ZdInitBadP.init2_bad with the hook checks on the install branch (as ZdInitRawZcP.init2_seg0_zc: strm->zalloc :=
   zcalloc, strm->opaque := 0, strm->zfree := zcfree from the GOT, then `bne level,-1`); the level / windowBits /
   strategy paths and ZdInitBadP.init2_seg0b_bad are             's (                ,                       ). The exit
   leaves the z_stream as zs_msg0_hz at (zcalloc, zcfree). NEW.
   [P:        's ZdInitBadP's text with        's substitutions; the install branch is P's (+ 0x90 .. + 0xb0), as in
   ZdInitRawZcP;                         ] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitCellP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.   (* image-free lemmas, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitBadP ZdInitRawHzP ZdInitRawZcP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the shared exit (+ 0x2f4) with a0 = Z_STREAM_ERROR: the epilogue *)
Definition bad_post_zc (j0 j1 : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv : Z) (ms' : machine_state) : Prop :=
  exists (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' : word),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m1 (seg_rom psegs)
    /\ mem_inv psegs m1 /\ stk psegs m1 lo (bv_unsigned sp) /\ rw_cells psegs m1 pv (zs_msg0_hz AddrP.f_zcalloc AddrP.f_zcfree j0 j1)
    /\ munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m1 /\ wmono psegs m m1.

Ltac bad_exit_zc :=
  eapply evt_cut; [eapply ZdInitRawP.init2_ret; [eassumption| lia| unfold ZdInitRawP.di_frame; eassumption]|];
  let ms := fresh "ms" in let E := fresh "E" in let STx := fresh "STx" in
  intros ms (E & STx); subst ms; apply evt_done; unfold bad_post_zc;
  do 11 eexists; split; [reflexivity|];
  split; [eassumption|]; split; [exact STx|]; split; [eassumption|]; split; eassumption.


Ltac seg0b_go_zc :=
  eapply init2_seg0b_bad; [lia| lia| lia| first [left; reflexivity| right; reflexivity]| lia| intros ? ?; bad_exit_zc].

(** the entry on parameters deflateInit2_ refuses: Z_STREAM_ERROR, strm->msg = Z_NULL, nothing else written *)
Lemma init2_bad_zc : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z) (j0 j1 : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m pv (zs_zc j0 j1) -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> AddrP.img_hi <= lo ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = true ->
  evt psegs (bad_post_zc j0 j1 m F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrP.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateInit2_) fc None m (seg_rom psegs)).
Proof.
  intros until j1. intros MI ST LOSP ZS PV0 PVH PV8 PVS PVI IMG LR WR MR SR DB.
  pose proof (di_bad_cases _ _ _ _ DB) as DBC. clear DB.
  unfold zs_zc in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  carve_frame 80%nat ST.
  (* prologue (zlib 1.4,                    s8 saved too): addi sp ; ten sd ; mv t0,a0. STATEMENT CHANGE on a 1.4
     code fact, as ZdInitRawZcP's: the hook addresses are computed pc-relative (`auipc ; add`, crc32_z+0x34c / crc32_z+0x364 in
     the plain 1.4 ELF), so the two GOT premises are gone *)
  do 12 zstep.
  (* li a0,-6 ; beqz version ; li t1,112 ; bne stream_size ; lbu ; li a7,'1' ; bne *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
  (* li a0,-2 ; beqz strm *)
  zstep. zstep. br_f B3. try clear B3.
  (* ld zalloc (= 0) ; sd zero,48 (msg) ; beqz: the install branch *)
  zstep. zstep. zstep. br_t B5. try clear B5.
  (* + 0x90: auipc ; ld a6 <- the GOT's zcalloc ; sd a6,64 (zalloc) ; sd zero,80 (opaque) ; ld zfree (= 0) ; bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep. br_f B6. try clear B6.
  (* + 0xa8: auipc ; ld a7 <- the GOT's zcfree ; sd a7,72 (zfree) ; li a7,-1 ; bne level,-1 *)
  zstep. zstep. zstep. zstep. zstep.
  unfold di_level, di_wrap, di_wb in DBC.
  destruct (Z.eq_dec level (-1)) as [L1|L1].
  - (* Z_DEFAULT_COMPRESSION: li a1,6 ; bgez wb *)
    br_f B7. try clear B7. zstep. zstep.
    rewrite (proj2 (Z.eqb_eq level Z_DEFAULT_COMPRESSION) L1) in DBC. cbv beta iota in DBC.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + (* raw: li a7,-15 ; bltu wb,-15 *)
      br_f B8. try clear B8. zstep. zstep.
      destruct (Z_lt_le_dec wb (-15)) as [W15|W15]; [br_t B9; bad_exit_zc|].
      br_f B9. try clear B9.
      (* li s4,0 ; negw ; li a7,1 ; li t1,4 ; bgeu 4,strategy *)
      zstep. zstep. rewrite ZdInitRawU.negw_small by lia. zstep. zstep. zstep.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in DBC. cbv beta iota in DBC.
      destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
      2-3: br_f B10; zstep; bad_exit_zc.
      br_t B10. try clear B10. seg0b_go_zc.
    + br_t B8. try clear B8.
      (* li a7,16 ; bltu wb,16 *)
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * (* gzip: addiw wb,-16 ; li s4,2 ; li a7,1 ; li t1,4 ; bgeu 4,strategy *)
        br_f B9. try clear B9.
        zstep. try rewrite (Z.mod_small wb 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_f B10; zstep; bad_exit_zc.
        br_t B10. try clear B10. seg0b_go_zc.
      * (* zlib: li a7,0 ; li s4,1 ; li t1,4 ; bltu 4,strategy *)
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_t B10; bad_exit_zc.
        br_f B10. try clear B10. seg0b_go_zc.
  - br_t B7. try clear B7.
    rewrite (proj2 (Z.eqb_neq level Z_DEFAULT_COMPRESSION) L1) in DBC. cbv beta iota in DBC.
    (* bltz wb *)
    zstep.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + br_t B8. try clear B8. zstep. zstep.
      destruct (Z_lt_le_dec wb (-15)) as [W15|W15]; [br_t B9; bad_exit_zc|].
      br_f B9. try clear B9.
      zstep. zstep. rewrite ZdInitRawU.negw_small by lia. zstep. zstep. zstep.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in DBC. cbv beta iota in DBC.
      destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
      2-3: br_f B10; zstep; bad_exit_zc.
      br_t B10. try clear B10. seg0b_go_zc.
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. try rewrite (Z.mod_small wb 18446744073709551616) by lia. rewrite ZdInitRawU.swrap_id32 by lia.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_f B10; zstep; bad_exit_zc.
        br_t B10. try clear B10. seg0b_go_zc.
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in DBC. cbv beta iota in DBC.
        destruct (Z_le_gt_dec 0 st0) as [S0|S0]; [destruct (Z_le_gt_dec st0 4) as [S4|S4]|].
        2-3: br_t B10; bad_exit_zc.
        br_f B10. try clear B10. seg0b_go_zc.
Qed.

