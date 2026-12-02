(*                      (claim                                   item (1),                      ;                 ): AU
   D17b/DUAU/Tr2/Zi/B_i1F = the 11-15 Both route of D17b/Both/DUA/Zi/B_i1F.v (      unreplayed copy, md5         ):
   port_r4 +             (paths only), retarget_r5 +             (byte-identical: no image literal), then     , proof
   text only: the final block of bi1_zaS_ok one sentence per step, its disjointness goals on the arithmetic facts first
   (disjB, the original disj as the fallback; TL2's size of bi1_ztail as the literal 7164 by change, which the cbn of its
   unary sizes took 32 s for), SZf's proof one sentence per step, `do 10 zstep` and one long `all:` chain split. NO
   STATEMENT CHANGED.
   DATA CHECK (                  ; AU r2 pin api-driver.asan-ubsan, function-relative): inflateInit_ is 700 bytes / 175
   instructions, EQUAL to the 11-15 Both build up to addresses (its three differing low halves read the .got slot of
   __asan_shadow_memory_dynamic_address and form zcalloc+0 / zcfree+0, the same targets on both builds); the walked
   image data is that .got slot only. 7176 = AddrAUo.osz_inflate_state = sizeof(inflate_state), formed at
   inflateInit_+0x124 / +0x128 (0x2000 - 1016) as the zalloc size; 16180 = HEAD, formed at inflateInit_+0x198 / +0x19c
   (0x4000 - 204) and stored to state + 8 (mode) at inflateInit_+0x1a0, before the call to inflateReset2. *)
(*            (shared C5               , rules                ):                         ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/B_i1F.v (unit-d (               ),           ;             's        of         B_i1F is
   unit-d's, OWNERS rows 22-28): the walks of       's Both/DUA/Zi/B_i1Stmt, the both inflateInit_ (175
   instructions, l.112841-      ) in the footprint form. A NEW TEXT: the ASan inflateInit_ is a jump into
   inflateInit2_, so there is no template. The recipe is my Both/DUA/Zi/A_ibiF (the version byte and its shadow slow
   path, the hooks' shadow checks) and the ASan DUA/Zi/A_i2Fd (the memset of the grant through Both/DUA/Zd/A_dkitF.amsR,
   then the set-up stores over the zeroed grant cut into pieces, with the big tail set aside):
   - bi1_enter_ok / bi1Z_enter_ok: the prologue (80-byte frame, ten saves), version <> NULL, its byte's shadow (fast
     path and slow path), stream_size = 112, version[0] = '1', strm <> NULL, UBSan's strm & 7 to `unimp`, msg := NULL,
     the hooks (set, or defaulted to zcalloc / zcfree / opaque 0), strm->zalloc(opaque, 1, 7176);
   - bi1_za0_ok: NULL: return Z_MEM_ERROR;
   - bi1_zaS_ok: __asan_memset(S, 0, 7176), strm->state := S (UBSan: S & 7), state->strm := strm, mode := HEAD, then
     inflateReset2(strm, 15);
   - bi1_r2_ok: inflateReset2 returned Z_OK: return Z_OK. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import B_i1Stmt.   (* A_rkKitA: sh_atx, sh_rd, hide, unhide *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac disj := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
(**      (         ): drop every hypothesis that is no arithmetic fact (A_i1wA's arith_only), and disj on what is left
    first; the original disj stays as the fallback *)
Local Ltac arith_onlyB :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | @eq Z _ _ => fail | @eq nat _ _ => fail | @eq N _ _ => fail | @eq positive _ _ => fail
             | Z.le _ _ => fail | Z.lt _ _ => fail | Z.ge _ _ => fail | Z.gt _ _ => fail | le _ _ => fail | lt _ _ => fail
             | _ /\ _ => fail | _ \/ _ => fail | ~ _ => fail
             | _ => clear H
             end
         end.
Local Ltac disjB :=
  first [ (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add length];
           rewrite ?repeat_length; repeat match goal with H : id _ |- _ => unfold id in H end;
           arith_onlyB; repeat split; try exact I; lia)
        | disj ].

(** the zeroed grant after the memset, as the two cells the set-up stores replace (strm at S, mode at S + 8) and the
    tail that stays zero (ai2_zstate's other twelve cells: every piece below 5000 bytes, see A_i2Fk) *)
Definition bi1_ztail : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 40; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 96; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 640; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 576; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 2888; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 2888; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 16].

Lemma bi1_zsplit : forall (m : word -> option byte) S,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7176 (repeat (Z_to_bv 8 0) 7176)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 12) bi1_ztail.
Proof.
  intros m S H.
  assert (J : rw_cells psegs m S ([ai2_z 8; ai2_z 4] ++ bi1_ztail)).
  { eapply InitMem.rw_cells_recast; [exact H| | |].
    - unfold bi1_ztail, ai2_z. cbn [app cells_wf cell_wf].
      repeat (split; [apply repeat_length|]). exact I.
    - unfold bi1_ztail, ai2_z. cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - reflexivity. }
  apply Startup_kit.rw_cells_app in J. exact J.
Qed.

Lemma bi1_zglue : forall (m : word -> option byte) S pv,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 16180)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 12) bi1_ztail ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_zstate pv).
Proof.
  intros m S pv H1 H2.
  change (ai2_zstate pv) with ([C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180)] ++ bi1_ztail).
  apply (proj2 (Startup_kit.rw_cells_app psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180)] bi1_ztail)).
  split; [exact H1| exact H2].
Qed.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** back from strm->zalloc with NULL: beqz a0 (taken, + 0x1ec) ; li s4,-4 ; j + 0x1f8 ; mv a0,s4 ; the 10 restores ;
    add sp,sp,80 ; ret (l.112942-      , l.112952-      ) *)
Lemma bi1_za0_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.B_i1Stmt.bi1_za0.
Proof.
  unfold bi1_za0.
  intros RNG F fc sp lo pv Q m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I1_RA_ZA, bi1_frame, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  zstep. if_true. zstep. zstep. zstep. do 11 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 80)] => replace (a + 80) with sp by lia end.
  apply K. exact ST.
Qed.

(** back from inflateReset2 with Z_OK: beqz a0 (taken, + 0x1f4) ; li s4,0 ; mv a0,s4 ; the 10 restores ;
    add sp,sp,80 ; ret (l.112941, l.112952-      ) *)
Lemma bi1_r2_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.B_i1Stmt.bi1_r2.
Proof.
  unfold bi1_r2.
  intros RNG F fc sp lo pv Q m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I1_RA_R2, bi1_frame, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  zstep. if_true. zstep. zstep. do 11 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 80)] => replace (a + 80) with sp by lia end.
  apply K. exact ST.
Qed.

(** the prologue, the checks, msg := NULL, the hooks set: to strm->zalloc (l.112841-      ; the version byte's
    shadow slow path l.112965-      ) *)
Lemma bi1_enter_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.B_i1Stmt.bi1_enter.
Proof.
  unfold bi1_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st zah zfh opq
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZA ZAE ZF ZO VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_II, A_I1_RA_ZA, II_STATE_SIZE, bi1_frame, aii_strm, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 80)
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
  pose proof (munch_refl [(sp - 80, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  (* PROLOGUE: the frame, the 10 saves ; li s4,-6 ; beqz a1 (version) *)
  zstep. carve_frame 80%nat ST. do 3 zstep. do 3 zstep. do 2 zstep. do 2 zstep.
  zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s5 = SHB ; srl a3,a1,3 ; add a3,a3,s5 ; lb a3 = shadow(VER) *)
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
  (* bnez a3: vk = 0 falls through; otherwise the slow path (and a4,a1,7 ; blt a4,a3) comes back to + 0x50 *)
  destruct VOK as [V0|(V1 & V2)];
    [ subst vk; zstep; if_false
    | zstep; brF_t K0; clear K0;
      zstep; zstep; replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8;
      brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia); clear K0 ].
  (* li a3,112 ; bne a2,a3 ; lbu a1 = '1' ; li a2,49 ; bne *)
  all: zstep; zstep; if_false; zstep; zstep; zstep; if_false.
  (* beqz a0 (strm) ; both: and a1,a0,7 ; bnez -> unimp *)
  all: zstep; brF_f K2; clear K2; zstep; zstep; brF_f KTa; clear KTa.
  (* add a1,a0,48 ; srl a2 ; add a2 ; lbu shadow(pv + 48) ; bnez ; sd zero -> msg *)
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_false; zstep.
  (* add a1,a0,64 ; srl a2 ; add a2 ; lbu a3 = shadow(pv + 64) ; bnez ; ld a3 = zalloc ; add s0,a0,80 ;
     bnez a3 (taken, + 0xd0) *)
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 64) 8; sh_rd SZP 8; zstep; zstep; if_false;
       zstep; zstep; zstep; brF_t K4; clear K4.
  (* add s1,a0,72 ; srl s6 ; add s6 ; lbu shadow(pv + 72) ; bnez ; ld a3 = zfree ; bnez a3 (taken, + 0x100) *)
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 72) 9; sh_rd SZP 9; zstep; zstep; if_false;
       zstep; zstep; brF_t K5; clear K5.
  (* lbu a2 = shadow(pv + 64) again ; bnez ; mv s4,a0 ; srl s7,s0,3 ; add s7 ; lbu shadow(pv + 80) ; bnez *)
  all: sh_rd SZP 8; zstep; zstep; if_false; zstep;
       zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false.
  (* ld a3 = zalloc ; ld a0 = opaque ; lui ; addw s2 = 7176 ; li a1,1 ; mv a2,s2 ; jalr a3 *)
  all: (do 7 zstep); rewrite ret_pc_even by lia.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZP1 := fresh "SZP1" in let RT1 := fresh "RT1" in
         assert (SZP1 : shz0 psegs mm pv 112)
           by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
           by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia);
         replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]
       end.
Qed.

(** the same with the hooks NULL: zalloc := zcalloc, opaque := 0, zfree := zcfree (l.112879-      , l.112897-      ),
    then zcalloc(0, 1, 7176) *)
Lemma bi1Z_enter_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.B_i1Stmt.bi1Z_enter.
Proof.
  unfold bi1Z_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st opq
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZO VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_II, A_I1_RA_ZA, II_STATE_SIZE, bi1_frame, aii_strm, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 80)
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
  pose proof (munch_refl [(sp - 80, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  zstep. carve_frame 80%nat ST. do 3 zstep. do 3 zstep. do 2 zstep. do 2 zstep.
  zstep. zstep. brF_f K0. clear K0.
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
  destruct VOK as [V0|(V1 & V2)];
    [ subst vk; zstep; if_false
    | zstep; brF_t K0; clear K0;
      zstep; zstep; replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8;
      brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia); clear K0 ].
  all: zstep; zstep; if_false; zstep; zstep; zstep; if_false.
  all: zstep; brF_f K2; clear K2; zstep; zstep; brF_f KTa; clear KTa.
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_false; zstep.
  (* add a1,a0,64 ; srl a2 ; add a2 ; lbu a3 = shadow(pv + 64) ; bnez ; ld a3 = zalloc (NULL) ; add s0,a0,80 ;
     bnez a3 (not taken) *)
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 64) 8; sh_rd SZP 8; zstep; zstep; if_false;
       zstep; zstep; zstep; if_false.
  (* lbu a3 = shadow(pv + 64) again ; bnez ; auipc ; add a3 = zcalloc ; sd a3 -> zalloc ; srl a3,s0,3 ; add ;
     lbu shadow(pv + 80) ; bnez ; sd zero -> opaque *)
  all: sh_rd SZP 8; zstep; zstep; if_false; zstep; zstep; zstep.
  all: zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false; zstep.
  (* add s1,a0,72 ; srl s6 ; add s6 ; lbu shadow(pv + 72) ; bnez ; ld a3 = zfree (NULL) ; bnez a3 (not taken) ;
     lbu shadow(pv + 72) again ; bnez ; auipc ; add a3 = zcfree ; sd a3 -> zfree *)
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 72) 9; sh_rd SZP 9; zstep; zstep; if_false;
       zstep; zstep; if_false;
       sh_rd SZP 9; zstep; zstep; if_false; zstep; zstep; zstep.
  (* lbu a2 = shadow(pv + 64) ; bnez ; mv s4,a0 ; srl s7,s0,3 ; add s7 ; lbu shadow(pv + 80) ; bnez *)
  all: sh_rd SZP 8; zstep; zstep; if_false; zstep;
       zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false.
  (* ld a3 = zcalloc ; ld a0 = opaque (0) ; lui ; addw s2 = 7176 ; li a1,1 ; mv a2,s2 ; jalr a3 *)
  all: do 7 zstep.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZP1 := fresh "SZP1" in let RT1 := fresh "RT1" in
         assert (SZP1 : shz0 psegs mm pv 112)
           by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
           by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia);
         replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]
       end.
Qed.

(** back from strm->zalloc with the state S: beqz a0 (not taken) ; mv s3,a0 ; li a1,0 ; mv a2,s2 ;
    __asan_memset(S, 0, 7176) (A_dkitF.amsR) ; strm->state := S with UBSan's S & 7 ; state->strm := strm ;
    mode := HEAD ; inflateReset2(strm, 15) (l.112919-      ) *)
Lemma bi1_zaS_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.B_i1Stmt.bi1_zaS.
Proof.
  unfold bi1_zaS.
  intros MSR RNG F fc sp lo pv S Q m st zah zfh opq body x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP BS ST MI RT SZ0 FR ZS SZP ZA ZF ZFE ZO SB BL SZS AWIN K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct BS as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  unfold A_I1_RA_ZA, A_I1_RA_R2, II_STATE_SIZE, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  change (Z.to_nat 7176) with 7176%nat in SB, BL. change (7176 / 8) with 897 in RSS.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  (* the shadow ranges, as atoms *)
  pose proof (A_dkitF.win_nshzG (sp - 80) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (NS : Z.of_nat (nshz S 7176) = 897) by (rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (NP : Z.of_nat (nshz pv 112) = 14) by (rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (NL : Z.of_nat (nshz (sp - 80 - 4240) 144) = 18)
    by (rewrite (nshz_al (sp - 80 - 4240) 144) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 897 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 80 - 4096) /\ shadow_of (sp - 80 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHL : 2147450880 <= shadow_of (sp - 80 - 4240) /\ shadow_of (sp - 80 - 4240) + 18 = shadow_of (sp - 80 - 4096))
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (WS : shadow_of S + 897 <= shadow_of (sp - 80 - 4096) \/ shadow_of (sp - 80 - 4096) + 512 <= shadow_of S).
  { pose proof (A_dkitF.sh_apart_rng S 7176 (sp - 80 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - SST LO; lia)) as D.
    rewrite NS in D. exact D. }
  assert (WP : shadow_of pv + 14 <= shadow_of (sp - 80 - 4096) \/ shadow_of (sp - 80 - 4096) + 512 <= shadow_of pv).
  { pose proof (A_dkitF.sh_apart_rng pv 112 (sp - 80 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - PVA LO; lia)) as D.
    rewrite NP in D. exact D. }
  unfold bi1_frame, aii_strm in FR, ZS.
  (* beqz a0 (S <> 0) ; mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal __asan_memset *)
  zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep.
  (* __asan_memset(S, 0, 7176): the call's facts *)
  assert (SH0 : 0 < 7176 -> shz psegs m S 7176 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m S 7176)
    by (intros _; split; [exact (shz0_shz psegs m S 7176 ltac:(lia) ltac:(lia) SZS) | exact AWIN]).
  assert (SZW : stk_shz0 psegs m (sp - 80) 4096)
    by (unfold stk_shz0 in *; apply (shz0_sub psegs m (sp - 80 - (144 + 4096)) (144 + 4096));
        [lia | lia | lia | lia | lia | exact SZ0]).
  pose proof (proj2 (stk_split psegs m lo (sp - 80 - 4096) (sp - 80) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - 80 - 4096) 4096)
    by (eapply A_dkitF.stk_mappedA; [exact STW| lia| lia| lia]).
  assert (RSTKW : rng RNG (sp - 80 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (A_dkitF.amsR MSR RNG Q _ F fc) with (spc := sp - 80) (D := S) (c := 0) (n := 7176) (junk := body);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact SB | exact SH0 | exact RT | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZW | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; clear - SST LO; lia
    | exact RIMG | exact RSTKW | exact RS | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
  (* the facts at m1 *)
  assert (FR1 : rw_cells psegs m1 (sp - 80)
                  [C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| disj]).
  assert (ZS1 : rw_cells psegs m1 (pv + 48)
                  [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)])
    by (eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| disj]).
  assert (SZP1 : shz0 psegs m1 pv 112) by (eapply A_dkitF.shz0_transport; [exact SZP| exact MU1| rewrite NP; disj]).
  assert (SZS1 : shz0 psegs m1 S 7176) by (eapply A_dkitF.shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 80)) by (eapply A_dkitF.stk_wmonoA; [exact ST| lia| exact WM1]).
  destruct (bi1_zsplit m1 S DC) as (HD & TL). clear DC. unfold ai2_z in HD.
  (* the whole write set from m, and the stores' write set from m1 (the stepper carries both) *)
  assert (MUt : munch [(sp - 80 - 4096, sp); (shadow_of (sp - 80 - 4096), shadow_of (sp - 80)); (pv + 56, pv + 64);
                       (S, S + 7176)] m m1).
  { rewrite EW. eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx;
      intuition lia. }
  clear MU1 FR ZS SB SZP SZS ST.
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 12)] m1) as MUa. pose proof (wmono_refl psegs m1) as WMa.
  hide TL. hide SZ1. hide SZ0.
  (* add s2,s4,56 ; srl s8 ; add s8 ; lbu shadow(pv + 56) ; bnez *)
  unfold shz0 in SZP1, SZS1. rewrite (nshz_al pv 112) in SZP1 by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS1 by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP1. change (Z.to_nat (7176 / 8)) with 897%nat in SZS1.
  unfold shadow_of in SZP1, SZS1, RPVS, RSS |- *. unfold SHB in SZP1, SZS1, RPVS, RSS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP1 7. zstep. zstep. if_false.
  (* and a1,s3,7 ; sd s3 -> strm->state ; both: bnez a1 -> unimp *)
  zstep. zstep. zstep. brF_f KT0. clear KT0.
  (* srl a1,s3,3 ; add a1,s5 ; lbu shadow(S) ; bnez ; mv a0,s4 ; sd s4 -> state->strm *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS1 0. zstep. zstep. if_false. zstep. zstep.
  (* add a1,s3,8 ; srl a2 ; add a2 ; lb shadow(S + 8) ; bnez ; lui a2,4 ; add a2,a2,-204 ; sw a2 -> mode *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS1 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  zstep. zstep. zstep.
  (* li a1,15 ; jal inflateReset2 *)
  zstep. zstep.
  replace (SVP + 7) with (Z.shiftr (pv + 56) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  (*      (         , proof text only): the final block, one sentence per step (round iapi2: 36.0 s u as ONE sentence;
           round iapi4: the TL2 step 33.3 s u); each step reads the final memory mf from the goal again. TL2's and SZf's
     disjointness goals go first on a context cut to its arithmetic facts (disjB), with the original disj as the fallback. *)
  unhide TL; unhide SZ1; unhide SZ0.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (TL2 : rw_cells psegs mf (S + 12) bi1_ztail)
      by (eapply rw_cells_transport; [exact TL| exact MUa| exact WMa|
          (* 7164 = cells_size bi1_ztail = AddrAUo.osz_inflate_state - 12 (the state's tail S + 12 .. S + 7176 after strm and
             mode); the change is kernel-checked against bi1_ztail's definition *)
          first [ (change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size bi1_ztail)) with 7164; disjB)
                | (unfold bi1_ztail, ai2_z; disjB) ] ])
  end.
  (* the stepper carried WM1 (wmono m m1) to the final memory *)
  pose proof WM1 as WMf.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (RTf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mf)
      by (eapply A_dkitF.rt_cellsA_hiW; [exact RT| exact MUt| exact WMf|]; rewrite EW; repeat constructor; cbn [fst]; lia)
  end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZf : stk_shz0 psegs mf (sp - 80) (144 + 4096))
  end.
  { (*      (         ): SZf's proof one sentence per step (round iapi5: 2.06 s u as one sentence) *)
    unfold stk_shz0 in *.
    lazymatch goal with |- shz0 _ ?mf _ _ =>
      assert (LOW : shz0 psegs mf (sp - 80 - 4240) 144);
      [ eapply A_dkitF.shz0_transport; [| exact MUt|];
        [ apply (shz0_sub psegs m (sp - 80 - (144 + 4096)) (144 + 4096)); [lia | lia | lia | lia | lia | exact SZ0]
        | rewrite NL, EW; disjB ]
      | ]
    end.
    lazymatch goal with |- shz0 _ ?mf _ _ =>
      assert (UP : shz0 psegs mf (sp - 80 - 4096) 4096)
        by (eapply A_dkitF.shz0_transport; [exact SZ1| exact MUa| rewrite NW; disjB])
    end.
    replace (sp - 80 - (144 + 4096)) with (sp - 80 - 4240) by lia.
    apply shz0_app; [lia | lia | lia | clear - SP16; Z.div_mod_to_equations; lia
                    | clear - SP16; Z.div_mod_to_equations; lia | lia | exact LOW |].
    replace (sp - 80 - 4240 + 144) with (sp - 80 - 4096) by lia. exact UP. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZPf : shz0 psegs mf pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP1)
  end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZSf : shz0 psegs mf S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS1)
  end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    eapply K; [ exact MUt | exact WMf | exact MI1 | exact RTf | exact ST1 | exact SZf | exact FR1 | exact ZS1
              | exact SZPf | exact (bi1_zglue mf S pv HD TL2) | exact SZSf ]
  end.
Qed.

End Walk.
