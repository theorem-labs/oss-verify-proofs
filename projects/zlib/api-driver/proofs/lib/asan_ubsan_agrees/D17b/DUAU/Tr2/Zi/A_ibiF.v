(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_ibiF.v (unit-d (               ),           ;             's cut
                                     ): the both re-walk of DUA/Zi/A_ibiF.v against       's Both/DUA/Zi/A_ibiStmt.
   The both inflateBackInit_ (203 instructions) adds UBSan's strm & 7 check after the window test and the
   grant's alignment check around the strm->state store (to `unimp`), closed on `pv mod 8 = 0` and the grant's
   `S mod 8 = 0`; the zalloc call is prepared in another order with the same instruction counts. Steps marked "both"
   differ from the template; the other comments are the template's. *)
(*                      (claim                         ;                    /       ): the AU r2 port by the Both route
   (port_r4 +             + retarget_r5 +            ; retarget_r5 changed nothing in this text). Dis check (            ,
   function-relative): the AU r2 inflateBackInit_ is 203 instructions, as this Both walk has it. The absolute addresses of
   the 11-15 comments are removed (symbol plus offset only). *)
(*        (arm 24 on ASan, (a) of           item 4; r0 PROOF           ): the walks of DUA/Zi/A_ibiStmt (r1),
   inflateBackInit_ on the set-17 dsl ASan image in the footprint form, with its shadow checks, in pc-inflate's A_iinitF
   recipe (disas:                                       ):
   - abiA_enter_ok: the prologue (48-byte frame, 5 saves), the checks (version, its shadow byte, stream_size, '1',
     windowBits, strm, window), msg := NULL, the hooks' and opaque's shadow checks, the call strm->zalloc;
   - abiA_za0_ok: NULL: return Z_MEM_ERROR;
   - abiA_zaS_ok: strm->state := S and the state's fields, return Z_OK. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ibiStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(* a cell list at A as its head cell and its tail at B (and back) *)
Lemma rw_cells_uncons_at : forall segs m A c cs B,
  rw_cells segs m A (c :: cs) -> A + Z.of_nat (csize c) = B -> rw_cells segs m A [c] /\ rw_cells segs m B cs.
Proof.
  intros segs m A c cs B H E. subst B.
  pose proof (proj1 (Startup_kit.rw_cells_app segs m A [c] cs) H) as H'. cbn [cells_size] in H'.
  rewrite Nat.add_0_r in H'. exact H'.
Qed.

Lemma rw_cells_cons_at : forall segs m A c cs B,
  rw_cells segs m A [c] -> A + Z.of_nat (csize c) = B -> rw_cells segs m B cs -> rw_cells segs m A (c :: cs).
Proof.
  intros segs m A c cs B H1 E H2. subst B.
  apply (proj2 (Startup_kit.rw_cells_app segs m A [c] cs)). cbn [cells_size]. rewrite Nat.add_0_r. split; assumption.
Qed.

Lemma rw_cells_app_at : forall segs m A cs1 cs2 B,
  rw_cells segs m A cs1 -> A + Z.of_nat (cells_size cs1) = B -> rw_cells segs m B cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 B H1 E H2. subst B. exact (proj2 (Startup_kit.rw_cells_app segs m A cs1 cs2) (conj H1 H2)).
Qed.

(* the stores' footprint *)
(* zlib 1.4 (                 ): the 1.4 groups: dmax S + 32; wbits / wsize / whave / wnext S + 68 .. S + 84; window
   S + 88; sane S + 7160 (           the 11-15 comment's absolute image range is removed, symbol plus offset only) *)
Definition abiW (pv S : Z) : list ivl :=
  [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96); (S + 7160, S + 7164)].

(* the state after the walk: the four written field groups (at mf) and the grant's other bytes, unchanged since m
   (outside the stores' footprint), as abi_state_cells' thirteen cells. The walk carries only the small written cells:
   a 4000-byte cell in a transported hypothesis costs each store ~37 s *)
Lemma abi_state_rebuild : forall m mf pv S body (v32 v68 v72 v76 v80 v88 v7160 : word),
  0 <= S -> S + 7176 <= 2 ^ 64 -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  rw_cells psegs m S [CB (Z.to_nat 7176) body] -> munch (abiW pv S) m mf -> wmono psegs m mf ->
  rw_cells psegs mf (S + 32) [C4 v32] ->
  rw_cells psegs mf (S + 68) [C4 v68; C4 v72; C4 v76; C4 v80] ->
  rw_cells psegs mf (S + 88) [C8 v88] ->
  rw_cells psegs mf (S + 7160) [C4 v7160] ->
  exists j0 j1 jp j3 j3' j4,
    rw_cells psegs mf S [CB 32 j0; C4 v32; CB 32 j1; C4 v68; C4 v72; C4 v76; C4 v80; CB 4 jp; C8 v88;
                         CB 4000 j3; CB 3064 j3'; C4 v7160; CB 12 j4].
Proof.
  intros m mf pv S body v32 v68 v72 v76 v80 v88 v7160 S0 SH SPV SB MU WM W32 W68 W88 W7160.
  apply (rw_cells_split_CB psegs m S [] _ _ [] [32; 4; 32; 16; 4; 8; 4000; 3064; 4; 12]%nat) in SB; [| reflexivity].
  cbn [app mk_CB_cells] in SB.
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 32) SB eq_refl) as (P0 & SB1).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 36) SB1 (ltac:(lia) : S + 32 + 4 = S + 36)) as (_ & SB2).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 68) SB2 (ltac:(lia) : S + 36 + 32 = S + 68)) as (P1 & SB3).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 84) SB3 (ltac:(lia) : S + 68 + 16 = S + 84)) as (_ & SB4).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 88) SB4 (ltac:(lia) : S + 84 + 4 = S + 88)) as (PP & SB5).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 96) SB5 (ltac:(lia) : S + 88 + 8 = S + 96)) as (_ & SB6).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 4096) SB6 (ltac:(lia) : S + 96 + 4000 = S + 4096)) as (P3 & SB7).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 7160) SB7 (ltac:(lia) : S + 4096 + 3064 = S + 7160)) as (P3' & SB8).
  destruct (rw_cells_uncons_at _ _ _ _ _ (S + 7164) SB8 (ltac:(lia) : S + 7160 + 4 = S + 7164)) as (_ & P4).
  assert (D0 : disjoint_from (abiW pv S) S 32) by (unfold abiW; cbn [disjoint_from]; repeat split; lia).
  assert (D1 : disjoint_from (abiW pv S) (S + 36) 32) by (unfold abiW; cbn [disjoint_from]; repeat split; lia).
  assert (DP : disjoint_from (abiW pv S) (S + 84) 4) by (unfold abiW; cbn [disjoint_from]; repeat split; lia).
  assert (D3 : disjoint_from (abiW pv S) (S + 96) 4000) by (unfold abiW; cbn [disjoint_from]; repeat split; lia).
  assert (D3' : disjoint_from (abiW pv S) (S + 4096) 3064) by (unfold abiW; cbn [disjoint_from]; repeat split; lia).
  assert (D4 : disjoint_from (abiW pv S) (S + 7164) 12) by (unfold abiW; cbn [disjoint_from]; repeat split; lia).
  pose proof (rw_cells_transport psegs (abiW pv S) m mf _ _ P0 MU WM D0) as T0.
  pose proof (rw_cells_transport psegs (abiW pv S) m mf _ _ P1 MU WM D1) as T1.
  pose proof (rw_cells_transport psegs (abiW pv S) m mf _ _ PP MU WM DP) as TP.
  pose proof (rw_cells_transport psegs (abiW pv S) m mf _ _ P3 MU WM D3) as T3.
  pose proof (rw_cells_transport psegs (abiW pv S) m mf _ _ P3' MU WM D3') as T3'.
  pose proof (rw_cells_transport psegs (abiW pv S) m mf _ _ P4 MU WM D4) as T4.
  do 6 eexists.
  apply (rw_cells_cons_at _ _ _ _ _ (S + 32) T0 eq_refl).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 36) W32 (ltac:(lia) : S + 32 + 4 = S + 36)).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 68) T1 (ltac:(lia) : S + 36 + 32 = S + 68)).
  apply (rw_cells_app_at _ _ _ [C4 v68; C4 v72; C4 v76; C4 v80] _ (S + 84) W68
           (ltac:(lia) : S + 68 + 16 = S + 84)).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 88) TP (ltac:(lia) : S + 84 + 4 = S + 88)).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 96) W88 (ltac:(lia) : S + 88 + 8 = S + 96)).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 4096) T3 (ltac:(lia) : S + 96 + 4000 = S + 4096)).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 7160) T3' (ltac:(lia) : S + 4096 + 3064 = S + 7160)).
  apply (rw_cells_cons_at _ _ _ _ _ (S + 7164) W7160 (ltac:(lia) : S + 7160 + 4 = S + 7164)).
  exact T4.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma abiA_za0_ok : abiA_za0.
Proof.
  unfold abiA_za0.
  intros RNG F fc sp lo pv Q m jk x1 x8 x9 x18 x19
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_IBI_RA_ZA, abiA_frame in *.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  (* beqz a0 -> af3fc ; li a5,-4 ; mv a0,a5 ; the 5 restores ; add sp ; ret *)
  zstep. if_true. zstep. zstep. do 6 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 48)] => replace (a + 48) with sp by lia end.
  apply K. exact ST.
Qed.

Lemma abiA_enter_ok : abiA_enter.
Proof.
  unfold abiA_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st zah zfh opq wb w
    x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZA ZA2 ZF ZO WBR WR VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IBI, A_IBI_RA_ZA, IBI_STATE_SIZE, abiA_frame, abi_strm in *.
  unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 48)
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
  (* PROLOGUE: the frame, the 5 saves, li a5,-6 ; beqz a3 *)
  pose proof (munch_refl [(sp - 40, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  zstep. carve_frame 48%nat ST. do 5 zstep.
  zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s0 = SHB ; srl a6,a3,3 ; add a6,a6,s0 ; lb a6 = shadow(VER) *)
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
  (* bnez a6: vk = 0 falls through; otherwise the slow path (and a7,a3,7 ; blt a7,a6) comes back *)
  destruct VOK as [V0|(V1 & V2)].
  - subst vk. zstep. if_false.
    (* li a6,112 ; bne a4,a6 ; lbu a3 = '1' ; li a4,49 ; bne *)
    zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    (* addw a3,a1,-16 ; li a4,-8 ; li a5,-2 ; bltu a3,a4 : 8 <= windowBits <= 15 *)
    zstep. zstep. zstep. zstep.
    assert (EB : bv_ltu (Z_to_bv 64 (bv_swrap 32 (wb + -16))) (Z_to_bv 64 (-8)) = false).
    { rewrite bv_ltu_Z, !Z_to_bv_unsigned. apply Z.ltb_ge.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. clear - WBR. Z.div_mod_to_equations. lia. }
    rewrite EB; cbv iota. clear EB.
    (* beqz a0 (strm) ; beqz a2 (window) *)
    zstep. brF_f K2. clear K2. zstep. brF_f K3. clear K3.
    (* both: and a3,a0,7 ; bnez -> unimp *)
    zstep. zstep. brF_f KTa. clear KTa.
    (* add a3,a0,48 ; srl a4,a3,3 ; add a4,a4,s0 ; lbu shadow(pv + 48) ; bnez ; sd zero -> msg *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.
    (* add a3,a0,64 ; srl a6 ; add a6 ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; add a4,a0,80 ; bnez a5 (taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t K4. clear K4.
    (* add a5,a0,72 ; srl a7 ; add a7 ; lbu shadow(pv + 72) ; bnez ; ld zfree ; bnez t0 (taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K5. clear K5.
    (* lbu a5,0(a6) (shadow(pv + 64) again) ; bnez ; mv s1,a1 ; srl a1,a4,3 ; add a1,a1,s0 ; lbu shadow(pv + 80) ; bnez *)
    zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    (* mv s2,a2 ; mv s3,a0 ; ld a3 = zalloc ; ld a0 = opaque ; lui ; addw a2 = 7176 ; li a1,1 ; jalr a3 *)
    do 8 zstep.
    first [ rewrite ret_pc_even by lia | idtac ].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
            unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
        by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
  - (* the slow path: and a7,a3,7 ; blt a7,a6 (VER mod 8 < vk) back to af218 *)
    zstep. brF_t K0. clear K0.
    zstep. zstep. replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8.
    brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia). clear K0.
    zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep.
    assert (EB : bv_ltu (Z_to_bv 64 (bv_swrap 32 (wb + -16))) (Z_to_bv 64 (-8)) = false).
    { rewrite bv_ltu_Z, !Z_to_bv_unsigned. apply Z.ltb_ge.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. clear - WBR. Z.div_mod_to_equations. lia. }
    rewrite EB; cbv iota. clear EB.
    zstep. brF_f K2. clear K2. zstep. brF_f K3. clear K3.
    (* both: and a3,a0,7 ; bnez -> unimp *)
    zstep. zstep. brF_f KTa. clear KTa.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t K4. clear K4.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
    zstep. zstep. brF_t K5. clear K5.
    zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
    do 8 zstep.
    first [ rewrite ret_pc_even by lia | idtac ].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
            unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mm)
        by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1].
Qed.

Lemma abiA_zaS_ok : abiA_zaS.
Proof.
  unfold abiA_zaS.
  intros RNG F fc sp lo pv S Q m st wb w body jk x1 x8 x9 x18 x19
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR CS SZP WBR WR SB SZS S0 S8 SM SI SST SPV RS RSS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_IBI_RA_ZA, IBI_STATE_SIZE, abiA_frame in *.
  change (7176 / 8) with 897 in RSS.
  unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 48)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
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
  (* lia splits every visible disjunction: each store group shows only the placements it needs (A_iinitF) *)
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  (* the state's written field groups as small cells of their own; the grant's whole cell SB stays at m, hidden from
     the stores, and abi_state_rebuild puts the twelve cells together at the end *)
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 32 4 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW1.
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 68 16 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW2.
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 88 8 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW2b.
  pose proof (rw_cells_CB_sub m S (Z.to_nat 7176) body 7160 4 ltac:(lia) ltac:(lia) ltac:(lia) SB) as SW3.
  change (Z.to_nat 4) with 4%nat in SW1, SW3. change (Z.to_nat 16) with 16%nat in SW2.
  change (Z.to_nat 8) with 8%nat in SW2b.
  apply (rw_cells_split_CB psegs m (S + 68) [] 16 _ [] [4; 4; 4; 4]%nat) in SW2; [| reflexivity].
  cbn [app mk_CB_cells] in SW2.
  hide SB.
  pose proof (munch_refl [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96);
                          (S + 7160, S + 7164)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  (* beqz a0 (S <> 0) *)
  zstep. brF_f K0. clear K0.
  (* add a1,s3,56 ; srl a2 ; add a2 ; lbu shadow(pv + 56) ; bnez ; sd a0 -> strm->state *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  (* both: and a4,a0,7 (before the store) *)
  zstep.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.
  (* both: bnez a4 -> unimp ; mv a2,s2 ; mv a3,s1 *)
  zstep. brF_f KTb. clear KTb. zstep. zstep.
  unhide SM. unhide SST. unhide SPV.
  (* add a1,a0,32 ; srl a2 ; add a2 ; lb shadow(S + 32) ; mv a2,s2 ; mv a3,s1 ; bnez ; lui a4,8 ; add a1,a0,68 ;
     sw -> dmax (both: the two moves came before) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 32) 4. sh_rd SZS 4. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep.
  (* srl a4,a1,3 ; add ; lb shadow(S + 68) ; bnez ; sw a3 -> wbits *)
  zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
  (* add a1,a0,72 ; srl ; add ; lb shadow(S + 72) ; bnez ; li a1,1 ; sllw a3,a1,a3 ; add a1,a0,88 ; sw -> wsize *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 72) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep. zstep.
  (* srl a3,a1,3 ; add ; lbu shadow(S + 88) ; bnez ; sd a2 -> window *)
  zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false. zstep.
  (* add a1,a0,80 ; srl ; add ; lb shadow(S + 80) ; bnez ; sw zero -> wnext *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* add a1,a0,76 ; srl ; add ; lb shadow(S + 76) ; bnez ; sw zero -> whave *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* lui a1,2 ; addw a1,a1,-1032 ; add a0,a0,a1 ; srl a1,a0,3 ; add ; lb shadow(S + 7160) ; bnez ; li a5,0 ; li a1,1 ;
     sw -> sane ; j *)
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 7160) 895. sh_rd SZS 895. zstep.
  rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep. zstep. zstep.
  hide SM. hide SST. hide SPV.
  (* mv a0,a5 ; the 5 restores ; add sp ; ret *)
  zstep. do 6 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 48)] => replace (a + 48) with sp by lia end.
  (* the shadows unchanged; the state's twelve cells at mf *)
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
    assert (SZPf : shz0 psegs mf pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegs mf S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    pose proof (abi_state_rebuild m mf pv S body _ _ _ _ _ _ _ ltac:(lia) ltac:(lia) SPV SB MU WM SW1 SW2 SW2b SW3) as SC
  end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CS | | exact SZPf | exact SZSf].
  (* wsize: sllw a3,1,wbits *)
  rewrite (shl1_swrap wb) in SC by lia.
  destruct SC as (j0 & j1 & jp & j3 & j3' & j4 & SC). exists j0, j1, jp, j3, j3', j4. unfold abi_state_cells.
  exact SC.
Qed.

End Walk.
