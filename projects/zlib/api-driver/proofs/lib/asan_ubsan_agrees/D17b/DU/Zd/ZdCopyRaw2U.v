(* unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER A, part 2: the success path. *)
(* zlib 1.4 (                       , the deflateCopy re-walk on U;             's HAND-OFF ZdCopy       ): RE-WALKED on
   the 1.4 UBSan ELF (deflateCopy at deflate_fast+0x230;                                ), after s2's ZdCopyRawU (D35, part 1: the
   frame, segments 0 - 5 to the failure exits, the frees). Registers on this path: s3 = dest (pd), s2 = source (pv),
   s1 = the source's state (S), s0 = the copy (NS), s4 = NS + 5888, s5 = S + 5888. Cut where each memcpy returns
   (s2's plan,               ), so that no lemma carries more than two memcpys and each takes only the cells it reads:
   - [dc_ok1] + 0x164 -> + 0x1c4: pending_buf stored, the four pointers non-NULL, memcpy(dest, source, 112),
     dest->state := NS, NS->strm := dest, memcpy(W, ss->window, ss->high_water) (the window's in-use run only). *)
(*           decmap_u: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2U.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdInitRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkU ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_uwrunU.   (* memcpy_Z0, cb_split3 / cb_merge3: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdCopyRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (*            rw_cells_app (dc_split3 / dc_merge3) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition apart (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.

(** the copy's record once deflateCopy has stored the pending_buf pointer and the copy's strm *)
Definition dc_ok1c (c : dcs) (pd B : Z) : dcs :=
  dc_set c pd B (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

(** a run's first [n] bytes laid over a buffer's bytes (deflateCopy copies each buffer only as far as it is in use) *)
Definition over (n : Z) (src junk : list byte) : list byte := firstn (Z.to_nat n) src ++ skipn (Z.to_nat n) junk.

(**           (    , G09 speed; proof-only): a record's cells in three runs at offsets 0 / 176 / 5888. The stepper runs cbn
    [cells_size csize Nat.add] over the stored-to fact and simpl_sizes over every carried one; over the whole 35-cell record
    (unary CB 2728 / CB 2880) that was 73% of this text's time (Ltac profile). The walks below read and write only the first
    and last runs, so the middle one ([dc_big]: CB 2728 .. CB 2880) is kept hidden and carried by its size. *)
Definition dc_pre (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b6a c); C4 (Z_to_bv 64 (c_ss c))].
Definition dc_big (c : dcs) : list cell :=
  [CB 2728 (c_b7 c); C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c);
   C8 (Z_to_bv 64 (c_bd c)); CB 48 (c_b10 c); CB 2880 (c_b11 c)].
Definition dc_post (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c)); C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b12 c);
   C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b13 c); C8 (Z_to_bv 64 (c_hw c)); C4 (Z_to_bv 64 (c_sl c)); CB 4 (c_b14 c)].
(**           (    (2)): hide a hypothesis from lia / the stepper (unfold hide to use it again) *)
Ltac hide_h H := let T := type of H in change (hide T) in H.
Lemma dc_big_size : forall c, Z.of_nat (cells_size (dc_big c)) = 5712.
Proof. intros c. vm_compute. reflexivity. Qed.
Lemma dc_split3 : forall (m : mem) A c, rw_cells psegs m A (dc_cells c) ->
  rw_cells psegs m A (dc_pre c) /\ rw_cells psegs m (A + 176) (dc_big c) /\ rw_cells psegs m (A + 5888) (dc_post c).
Proof.
  intros m A c H. change (dc_cells c) with (dc_pre c ++ dc_big c ++ dc_post c) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H as [H1 H2].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H2 as [H2 H3].
  assert (E1 : Z.of_nat (cells_size (dc_pre c)) = 176) by (vm_compute; reflexivity).
  rewrite E1 in H2, H3. rewrite dc_big_size in H3.
  replace (A + 176 + 5712) with (A + 5888) in H3 by lia.
  exact (conj H1 (conj H2 H3)).
Qed.
(** the middle run's three tree pointers (l_desc / d_desc / bl_desc at + 2904 / 2928 / 2952: piece 5 stores them) apart from
    its two blank runs *)
Definition dc_mid (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c); C8 (Z_to_bv 64 (c_bd c));
   CB 48 (c_b10 c)].
Lemma dc_big_split : forall (m : mem) A c, rw_cells psegs m A (dc_big c) ->
  rw_cells psegs m A [CB 2728 (c_b7 c)] /\ rw_cells psegs m (A + 2728) (dc_mid c) /\ rw_cells psegs m (A + 2832) [CB 2880 (c_b11 c)].
Proof.
  intros m A c H. change (dc_big c) with ([CB 2728 (c_b7 c)] ++ dc_mid c ++ [CB 2880 (c_b11 c)]) in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H as [H1 H2].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H2 as [H2 H3].
  assert (E1 : Z.of_nat (cells_size [CB 2728 (c_b7 c)]) = 2728) by (vm_compute; reflexivity).
  assert (E2 : Z.of_nat (cells_size (dc_mid c)) = 104) by (vm_compute; reflexivity).
  rewrite E1 in H2, H3. rewrite E2 in H3. replace (A + 2728 + 104) with (A + 2832) in H3 by lia.
  exact (conj H1 (conj H2 H3)).
Qed.
Lemma dc_big_merge : forall (m : mem) A c, rw_cells psegs m A [CB 2728 (c_b7 c)] -> rw_cells psegs m (A + 2728) (dc_mid c) ->
  rw_cells psegs m (A + 2832) [CB 2880 (c_b11 c)] -> rw_cells psegs m A (dc_big c).
Proof.
  intros m A c H1 H2 H3. change (dc_big c) with ([CB 2728 (c_b7 c)] ++ dc_mid c ++ [CB 2880 (c_b11 c)]).
  assert (E1 : Z.of_nat (cells_size [CB 2728 (c_b7 c)]) = 2728) by (vm_compute; reflexivity).
  assert (E2 : Z.of_nat (cells_size (dc_mid c)) = 104) by (vm_compute; reflexivity).
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite E1. split; [exact H1|].
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite E2.
  replace (A + 2728 + 104) with (A + 2832) by lia. split; [exact H2| exact H3].
Qed.
Lemma dc_merge3 : forall (m : mem) A c, rw_cells psegs m A (dc_pre c) -> rw_cells psegs m (A + 176) (dc_big c) ->
  rw_cells psegs m (A + 5888) (dc_post c) -> rw_cells psegs m A (dc_cells c).
Proof.
  intros m A c H1 H2 H3. change (dc_cells c) with (dc_pre c ++ dc_big c ++ dc_post c).
  assert (E1 : Z.of_nat (cells_size (dc_pre c)) = 176) by (vm_compute; reflexivity).
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite E1. split; [exact H1|].
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app _ _ _ _ _)). rewrite dc_big_size.
  replace (A + 176 + 5712) with (A + 5888) by lia. split; [exact H2| exact H3].
Qed.

Section A2.
  Context {rc : runConstT}.

(* ===================================================================== *)
(** ** Piece 1 (+ 0x164 -> + 0x1c4) *)

Lemma dc_ok1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS B za zf opq : Z) (z0 z1 pdj wj wsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 < B < 2^64 ->
  1 <= c_ws c < 2^30 -> 0 < c_win c -> c_win c + 2 * c_ws c <= 2^64 -> 0 < c_prv c < 2^64 -> 0 < c_hd c < 2^64 ->
  0 <= c_win cs -> c_win cs + 2 * c_ws c <= 2^64 -> 0 <= c_hw cs <= 2 * c_ws c ->
  apart pd 112 pv 112 -> apart pd 112 NS 5968 -> apart pd 112 S 5968 -> apart pd 112 (c_win c) (2 * c_ws c) ->
  apart pd 112 (c_win cs) (2 * c_ws c) ->
  apart NS 5968 (c_win c) (2 * c_ws c) -> apart pv 112 (c_win c) (2 * c_ws c) -> apart S 5968 (c_win c) (2 * c_ws c) ->
  apart (c_win c) (2 * c_ws c) (c_win cs) (2 * c_ws c) -> apart NS 5968 pv 112 -> apart NS 5968 S 5968 ->
  apart NS 5968 (c_win cs) (2 * c_ws c) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m pd [CB 112 pdj] ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj] ->
  rw_cells psegs m (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 pd (zs_cells z0 NS za zf opq z1) -> rw_cells psegs m1 NS (dc_cells (dc_ok1c c pd B)) ->
     rw_cells psegs m1 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)] ->
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
     munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1c4))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_win c)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 pd)
                (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1c4))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 pd) (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x164))) fc None m (seg_rom psegs)).
Proof.
  intros until cs.
  intros MI PV0 PVH PD0 PDH PD8 S0 SH N0 NH BR WSR W0 WH P0 H0 WS0 WSH HWR
         A_PDPV A_PDNS A_PDS A_PDW A_PDWS A_NSW A_PVW A_SW A_WWS A_NSPV A_NSS A_NSWS ZV PDC NC SC WC WSC K.
  unfold apart in *.
  pose proof (munch_refl [(pd, pd + 112); (NS, NS + 5968)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC. clear SC.
  assert (WCh : hide (rw_cells psegs m (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj])) by exact WC. clear WC.
  assert (WSCh : hide (rw_cells psegs m (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])) by exact WSC. clear WSC.
  assert (ZVh : hide (rw_cells psegs m pv (zs_cells z0 S za zf opq z1))) by exact ZV.
  unfold zs_cells in ZV.
  (*            NS's record in three facts; the middle run (never read or written by this piece) hidden, carried by size *)
  destruct (dc_split3 _ _ _ NC) as (NCp & NCb & NCq). clear NC.
  unfold dc_pre in NCp. unfold dc_post in NCq.
  assert (NCbh : hide (rw_cells psegs m (NS + 176) (dc_big c))) by exact NCb. clear NCb.
  pose proof (munch_refl [(NS, NS + 176)] m) as MUr1.
  (*           (    (2)): the run's transports need only NS / pv, pd / NS, pd / S, NS / S apart; the other eight
     disjunctions hidden while it is stepped (br_f B0 was 3.6 s u with all twelve) *)
  hide_h A_PDPV. hide_h A_PDW. hide_h A_PDWS. hide_h A_NSW. hide_h A_PVW. hide_h A_SW. hide_h A_WWS. hide_h A_NSWS.
  (* + 0x164: ld a2,96(s0) ; mv a1,a0 ; sd a0,16(s0) ; beqz a2 *)
  zstep. zstep. zstep. zstep. br_f B0. try clear B0.
  (* ld a0,112(s0) ; beqz ; ld a0,120(s0) ; beqz ; beqz a1 *)
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. br_f B3. try clear B3.
  (* and a0,s3,7 ; bnez (trap) *)
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
  (* li a0,23 ; sll ; add s5,s1,a0 ; li a2,112 ; mv a0,s3 ; mv a1,s2 ; jal memcpy *)
  do 3 zstep. do 3 zstep. do 1 zstep.
  lazymatch goal with MUa : munch [(NS, NS + 176)] m ?M1, WMa : wmono _ m ?M1 |- _ =>
    assert (NCb1h : hide (rw_cells psegs M1 (NS + 176) (dc_big c)))
      by (unfold hide in NCbh |- *; eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCbh | exact MUa | exact WMa | cbn [disjoint_from]; clear - N0 NH; lia])
  end.
  clear NCbh MUr1.
  unfold hide in A_PDPV, A_PDW, A_PDWS, A_NSW, A_PVW, A_SW, A_WWS, A_NSWS.
  eapply memcpy_Z with (D := pd) (Sr := pv) (n := 112)
      (src := cells_bytes [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq); CB 24 z1])
      (junk := pdj);
    [lia | lia | lia | lia | lia | exact (rw_cells_bytes_at _ _ _ _ ZV)
    | rewrite cells_bytes_length by (eapply rw_cells_wf; exact ZV); reflexivity
    | exact PDC | lia | assumption | ].
  intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI2 DST2 SRC2.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x1ac)%Z))) by lia.
  assert (ZD2 : rw_cells psegs m2 pd [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf);
                                       C8 (Z_to_bv 64 opq); CB 24 z1])
    by (eapply recast_CB; [exact DST2 | eapply rw_cells_wf; exact ZV | reflexivity | reflexivity]).
  clear DST2 SRC2 PDC ZV.
  xport_all m0 m2 MU2 WM2.
  assert (NCb2h : hide (rw_cells psegs m2 (NS + 176) (dc_big c)))
    by (unfold hide in NCb1h |- *; eapply rw_cells_transport_n with (n := 5712);
        [exact (dc_big_size c) | exact NCb1h | exact MU2 | exact WM2 | cbn [disjoint_from]; clear - A_PDNS PD0 PDH N0 NH; lia]).
  clear NCb1h.
  assert (MU3 : munch [(pd, pd + 112); (NS, NS + 5968)] m m2)
    by (eapply munch_trans; [exact MU | eapply munch_weaken; [| exact MU2]; subfp]).
  assert (WM3 : wmono psegs m m2) by (eapply wmono_trans; eassumption).
  clear MU WM MU2 WM2.
  unfold hide in SCh.
  assert (SC2 : rw_cells psegs m2 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU3 | exact WM3 | cbn [disjoint_from]; lia]).
  (*            S's record in three facts too (loads only, from the first and last runs); the middle hidden *)
  destruct (dc_split3 _ _ _ SC2) as (SCp & SCb & SCq). clear SC2.
  unfold dc_pre in SCp. unfold dc_post in SCq.
  assert (SCbh : hide (rw_cells psegs m2 (S + 176) (dc_big cs))) by exact SCb. clear SCb.
  pose proof (munch_refl [(pd, pd + 112); (NS, NS + 176)] m2) as MUr2.
  pose proof (wmono_refl psegs m2) as WMr2.
  hide_h A_PDPV. hide_h A_PDW. hide_h A_PDWS. hide_h A_NSW. hide_h A_PVW. hide_h A_SW. hide_h A_WWS. hide_h A_NSWS.
  (* + 0x1ac: ld a0,96(s0) ; ld a1,96(s1) ; ld a2,64(s5) ; sd s0,56(s3) ; sd s3,0(s0) ; jal memcpy *)
  do 6 zstep.
  lazymatch goal with MUb : munch [(pd, pd + 112); (NS, NS + 176)] m2 ?M3, WMb : wmono _ m2 ?M3 |- _ =>
    unfold hide in NCb2h, SCbh;
    assert (NCb3 : rw_cells psegs M3 (NS + 176) (dc_big c))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCb2h | exact MUb | exact WMb | cbn [disjoint_from]; clear - A_PDNS PD0 PDH N0 NH; lia]);
    assert (SCb3 : rw_cells psegs M3 (S + 176) (dc_big cs))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size cs) | exact SCbh | exact MUb | exact WMb
          | cbn [disjoint_from]; clear - A_PDS A_NSS PD0 PDH S0 SH N0 NH; lia])
  end.
  clear NCb2h SCbh MUr2 WMr2.
  unfold hide in A_PDPV, A_PDW, A_PDWS, A_NSW, A_PVW, A_SW, A_WWS, A_NSWS.
  unfold hide in WCh, WSCh, ZVh.
  (*           (    (3)): each transport's lia gets only its two apart facts (2.45 s u for the three over twelve
     disjunctions); the plain lia stays as the fallback *)
  lazymatch goal with MU' : munch _ m ?M3, WM' : wmono _ m ?M3 |- evt _ _ (MS _ _ _ _ _ ?M3 _) =>
    assert (WC3 : rw_cells psegs M3 (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj])
      by (eapply rw_cells_transport_n; [apply cb_size; first [solve [clear - WSR; lia] | lia] | exact WCh | exact MU' | exact WM'
         | cbn [disjoint_from]; first [solve [clear - A_PDW A_NSW; lia] | lia]]);
    assert (WSC3 : rw_cells psegs M3 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; first [solve [clear - WSR; lia] | lia] | exact WSCh | exact MU' | exact WM'
         | cbn [disjoint_from]; first [solve [clear - A_PDWS A_NSWS; lia] | lia]]);
    assert (ZV3 : rw_cells psegs M3 pv (zs_cells z0 S za zf opq z1))
      by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact ZVh | exact MU' | exact WM'
         | cbn [disjoint_from]; first [solve [clear - A_PDPV A_NSPV; lia] | lia]])
  end.
  clear WCh WSCh ZVh SCh.
  assert (BLw : length wj = Z.to_nat (2 * c_ws c)) by first [ exact (proj1 (rw_cells_wf _ _ _ WC3)) | (pose proof (rw_cells_wf _ _ _ WC3) as WF; cbn in WF; tauto) ].
  assert (BLs : length wsrc = Z.to_nat (2 * c_ws c)) by first [ exact (proj1 (rw_cells_wf _ _ _ WSC3)) | (pose proof (rw_cells_wf _ _ _ WSC3) as WF; cbn in WF; tauto) ].
  rewrite <- BLw in WC3.
  destruct (H_uwrunU.cb_split3 _ (c_win c) wj 0 (Z.to_nat (c_hw cs)) WC3 ltac:(clear - BLw HWR WSR; lia)) as (WA & WMID & WCC).
  cbn [skipn firstn Nat.add] in WMID, WCC. rewrite Z.add_0_r in WMID, WCC. rewrite Z2Nat.id in WCC by (clear - HWR; lia).
  clear WC3 WA.
  pose proof (rw_cells_bytes_at _ _ _ _ WSC3) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
  rewrite <- (firstn_skipn (Z.to_nat (c_hw cs)) wsrc) in BW0. apply bytes_at_app in BW0. destruct BW0 as [SRCB _].
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?M3 _) =>
    eapply (H_uwrunU.memcpy_Z0 Q M3 F fc) with (D := c_win c) (Sr := c_win cs) (n := c_hw cs)
      (src := firstn (Z.to_nat (c_hw cs)) wsrc) (junk := firstn (Z.to_nat (c_hw cs)) wj)
  end.
  { clear - W0 WH WSR. lia. }
  { clear - W0 WH WSR HWR. lia. }
  { clear - WS0 WSH WSR. lia. }
  { clear - WS0 WSH WSR HWR. lia. }
  { clear - HWR WSR. lia. }
  { exact SRCB. }
  { rewrite length_firstn. clear - BLs HWR WSR. lia. }
  { exact WMID. }
  { clear - A_WWS HWR WSR. lia. }
  { assumption. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 WC4 SRC4.
  clear SRC4 SRCB WMID.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x1c4)%Z))) by (clear; lia).
  (*            the three runs of each record back into one fact *)
  lazymatch type of MU4 with munch _ ?M3 m4 =>
    pose proof (dc_merge3 M3 NS (dc_ok1c c pd B) NCp NCb3 NCq) as NC;
    pose proof (dc_merge3 M3 S cs SCp SCb3 SCq) as SC2
  end.
  clear NCp NCb3 NCq SCp SCb3 SCq.
  lazymatch type of MU4 with munch _ ?M3 m4 =>
    change (rw_cells psegs M3 NS (dc_cells (dc_ok1c c pd B))) in NC;
    change (rw_cells psegs M3 S (dc_cells cs)) in SC2;
    change (rw_cells psegs M3 pd (zs_cells z0 NS za zf opq z1)) in ZD2;
    assert (NC4 : rw_cells psegs m4 NS (dc_cells (dc_ok1c c pd B)))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_NSW HWR WSR; lia]);
    assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact SC2 | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_SW HWR WSR; lia]);
    assert (ZD4 : rw_cells psegs m4 pd (zs_cells z0 NS za zf opq z1))
      by (eapply rw_cells_transport_n with (n := 112);
          [reflexivity | exact ZD2 | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_PDW HWR WSR; lia]);
    assert (ZV4 : rw_cells psegs m4 pv (zs_cells z0 S za zf opq z1))
      by (eapply rw_cells_transport_n with (n := 112);
          [reflexivity | exact ZV3 | exact MU4 | exact WM4 | cbn [disjoint_from]; clear - A_PVW HWR WSR; lia]);
    assert (WSC4 : rw_cells psegs m4 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; clear - WSR; lia | exact WSC3 | exact MU4 | exact WM4
                                        | cbn [disjoint_from]; clear - A_WWS HWR WSR; lia]);
    assert (WCC4 : rw_cells psegs m4 (c_win c + c_hw cs) [CB (length wj - 0 - Z.to_nat (c_hw cs)) (skipn (Z.to_nat (c_hw cs)) wj)])
      by (eapply rw_cells_transport; [exact WCC| exact MU4| exact WM4| cbn; clear - BLw HWR WSR; lia]);
    clear NC SC2 ZD2 ZV3 WSC3 WCC
  end.
  assert (WN4 : rw_cells psegs m4 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)]).
  { unfold over.
    assert (LF : length (firstn (Z.to_nat (c_hw cs)) wsrc) = Z.to_nat (c_hw cs))
      by (rewrite length_firstn; clear - BLs HWR WSR; lia).
    replace (Z.to_nat (2 * c_ws c))
      with (length (@nil byte ++ firstn (Z.to_nat (c_hw cs)) wsrc ++ skipn (Z.to_nat (c_hw cs)) wj))
      by (rewrite !length_app, length_skipn, LF; cbn [length]; clear - BLw HWR WSR; lia).
    apply (H_uwrunU.cb_merge3 m4 (c_win c) [] (firstn (Z.to_nat (c_hw cs)) wsrc) (skipn (Z.to_nat (c_hw cs)) wj)).
    - cbn [length]. apply H_uwrunU.rw_cells_CB0'. clear - W0 WH WSR. lia.
    - cbn [length]. rewrite LF. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact WC4.
    - cbn [length]. rewrite LF, length_skipn. change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z2Nat.id by (clear - HWR; lia).
      replace (length wj - Z.to_nat (c_hw cs))%nat with (length wj - 0 - Z.to_nat (c_hw cs))%nat by (clear; lia). exact WCC4. }
  clear WC4 WCC4.
  lazymatch type of MU4 with munch _ ?M3 m4 =>
  lazymatch goal with MU' : munch _ m M3, WM' : wmono _ m M3 |- _ =>
    assert (MU5 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c)] m m4)
      by (clear - MU' MU4 HWR WSR W0 WH;
          eapply munch_trans; [eapply munch_weaken; [| exact MU']; subfp | eapply munch_weaken; [| exact MU4]; subfp]);
    assert (WM5 : wmono psegs m m4) by (clear - WM' WM4; eapply wmono_trans; [exact WM'| exact WM4])
  end end.
  apply K; [exact MI4 | exact ZD4 | exact NC4 | exact WN4 | exact ZV4 | exact SC4 | exact WSC4 | exact MU5 | exact WM5].
Qed.

(* ===================================================================== *)
(** ** Piece 2 (+ 0x1c4 -> + 0x2a0): prev, the first [dc_prev_n] entries *)

(** the number of prev entries deflateCopy copies, on the cells' values (= Api14.dcopy14_prev_n on the model's fields) *)
Definition dc_prev_n (cs : dcs) (ws : Z) : Z :=
  let d := wrap32 (c_ss cs - c_ins cs) in
  if negb (wrap32 (c_sl cs) =? 0) || (ws <? d) then ws else d.

Lemma wrap32_range : forall z, 0 <= wrap32 z < 2^32.
Proof.
  intros z. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

(** [(a | b) & 1] of two even addresses (the UBSan alignment check of two [Pos *]) *)
Lemma land_lor1_even : forall a b, 0 <= a -> 0 <= b -> a mod 2 = 0 -> b mod 2 = 0 -> Z.land (Z.lor a b) 1 = 0.
Proof.
  intros a b A0 B0 Ha Hb. rewrite Z.land_lor_distr_l. change 1 with (Z.ones 1).
  rewrite !Z.land_ones by lia. change (2^1) with 2. rewrite Ha, Hb. reflexivity.
Qed.

(** [sll 32 ; srl 31]: twice the low word *)
Lemma sl32_sr31 : forall x, Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * (x mod 2^32).
Proof.
  intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2^64) with (2^32 * 2^32). rewrite Z.mul_mod_distr_r by lia.
  replace (x mod 2^32 * 2^32) with (2 * (x mod 2^32) * 2^31) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.

(** [lw] then [beqz]: the loaded int is 0 iff the cell's low word is *)
Lemma eqb_sx32_0 : forall x, bv_eqb (sx32 (Z_to_bv 64 x)) (Z_to_bv 64 0) = (wrap32 x =? 0).
Proof.
  intros x. unfold bv_eqb, sx32, wrap32. rewrite !unsigned_lit_wrap.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  apply eq_iff_eq_true. rewrite !Z.eqb_eq. Z.div_mod_to_equations. lia.
Qed.

(** [bv_swrap 32] depends only on the low word *)
Lemma swrap32_mod : forall z1 z2, z1 mod 2^32 = z2 mod 2^32 -> bv_swrap 32 z1 = bv_swrap 32 z2.
Proof.
  intros z1 z2 E. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296 in E.
  rewrite (Z.add_mod z1), (Z.add_mod z2), E by lia. reflexivity.
Qed.

Lemma sx32_lit_mod : forall a, bv_unsigned (sx32 (Z_to_bv 64 a)) mod 2^32 = a mod 2^32.
Proof.
  intros a. unfold sx32. rewrite !unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** [lw ; lw ; subw]: the 32-bit difference of the two cells' low words *)
Lemma swrap_sub_sx32 : forall a b,
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 a)) - bv_unsigned (sx32 (Z_to_bv 64 b))) = bv_swrap 32 (a - b).
Proof.
  intros a b. apply swrap32_mod.
  rewrite Zminus_mod, (Zminus_mod a b), !sx32_lit_mod. reflexivity.
Qed.

(** [bltu] of that difference against w_size (a negative difference compares above it) *)
Lemma ltu_swrap_ws : forall z ws, 0 <= ws < 2^31 ->
  bv_ltu (Z_to_bv 64 (bv_swrap 32 z)) (Z_to_bv 64 ws) = (wrap32 z <? ws).
Proof.
  intros z ws Hws. unfold bv_ltu, wrap32. rewrite !unsigned_lit_wrap.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  apply eq_iff_eq_true. rewrite !Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.

Lemma swrap_mod32 : forall z, bv_unsigned (Z_to_bv 64 (bv_swrap 32 z)) mod 2^32 = wrap32 z.
Proof.
  intros z. unfold wrap32. rewrite unsigned_lit_wrap. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** + 0x288 -> + 0x2a0: the alignment check, the count doubled, memcpy(P, Ps, 2 n); the copy's and the source's
    states carried across *)
Lemma dc_ok2_cp : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS P Ps ws n : Z) (pj psrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  1 <= ws < 2^30 -> 0 < P -> P + 2 * ws <= 2^64 -> P mod 2 = 0 -> 0 <= Ps -> Ps + 2 * ws <= 2^64 -> Ps mod 2 = 0 ->
  apart P (2 * ws) Ps (2 * ws) -> apart NS 5968 P (2 * ws) -> apart S 5968 P (2 * ws) ->
  bv_unsigned a2 mod 2^32 = n -> 0 <= n <= ws ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m P [CB (Z.to_nat (2 * ws)) pj] -> rw_cells psegs m Ps [CB (Z.to_nat (2 * ws)) psrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells c) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 P [CB (Z.to_nat (2 * ws)) (over (2 * n) psrc pj)] ->
     rw_cells psegs m1 Ps [CB (Z.to_nat (2 * ws)) psrc] ->
     munch [(P, P + 2 * ws)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 P)
                a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 Ps) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI WSR P0 PH P2 PS0 PSH PS2 A_PPS A_NSP A_SP A2N NR NC SC PC PSC K.
  unfold apart in A_PPS, A_NSP, A_SP.
  assert (BLw : length pj = Z.to_nat (2 * ws)) by first [ exact (proj1 (rw_cells_wf _ _ _ PC)) | (pose proof (rw_cells_wf _ _ _ PC) as WF; cbn in WF; tauto) ].
  assert (BLs : length psrc = Z.to_nat (2 * ws)) by first [ exact (proj1 (rw_cells_wf _ _ _ PSC)) | (pose proof (rw_cells_wf _ _ _ PSC) as WF; cbn in WF; tauto) ].
  (* or a3,a0,a1 ; and a3,a3,1 ; bnez (trap) *)
  zstep. zstep. zstep.
  br_f_by BT ltac:(apply BT; apply land_lor1_even; lia). try clear BT.
  (* sll a2,a2,32 ; srl a2,a2,31 ; jal memcpy *)
  zstep. zstep. zstep.
  rewrite sl32_sr31, A2N.
  pose proof PC as PC0. rewrite <- BLw in PC0.
  destruct (H_uwrunU.cb_split3 _ P pj 0 (Z.to_nat (2 * n)) PC0 ltac:(lia)) as (PA & PMID & PCC).
  cbn [skipn firstn Nat.add] in PMID, PCC. rewrite Z.add_0_r in PMID, PCC. rewrite Z2Nat.id in PCC by lia.
  clear PC0 PA.
  pose proof (rw_cells_bytes_at _ _ _ _ PSC) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
  rewrite <- (firstn_skipn (Z.to_nat (2 * n)) psrc) in BW0. apply bytes_at_app in BW0. destruct BW0 as [SRCB _].
  eapply (H_uwrunU.memcpy_Z0 Q m F fc) with (D := P) (Sr := Ps) (n := 2 * n)
      (src := firstn (Z.to_nat (2 * n)) psrc) (junk := firstn (Z.to_nat (2 * n)) pj).
  { lia. } { lia. } { lia. } { lia. } { lia. }
  { exact SRCB. }
  { rewrite length_firstn. lia. }
  { exact PMID. }
  { lia. }
  { exact MI. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 PC4 SRC4.
  clear SRC4 SRCB PMID.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x2a0)%Z))) by lia.
  assert (NC4 : rw_cells psegs m4 NS (dc_cells c))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (PSC4 : rw_cells psegs m4 Ps [CB (Z.to_nat (2 * ws)) psrc])
    by (eapply rw_cells_transport_n; [apply cb_size; lia | exact PSC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (PCC4 : rw_cells psegs m4 (P + 2 * n) [CB (length pj - 0 - Z.to_nat (2 * n)) (skipn (Z.to_nat (2 * n)) pj)])
    by (eapply rw_cells_transport; [exact PCC | exact MU4 | exact WM4 | cbn; lia]).
  assert (PN4 : rw_cells psegs m4 P [CB (Z.to_nat (2 * ws)) (over (2 * n) psrc pj)]).
  { unfold over.
    assert (LF : length (firstn (Z.to_nat (2 * n)) psrc) = Z.to_nat (2 * n)) by (rewrite length_firstn; lia).
    replace (Z.to_nat (2 * ws))
      with (length (@nil byte ++ firstn (Z.to_nat (2 * n)) psrc ++ skipn (Z.to_nat (2 * n)) pj))
      by (rewrite !length_app, length_skipn, LF; cbn [length]; lia).
    apply (H_uwrunU.cb_merge3 m4 P [] (firstn (Z.to_nat (2 * n)) psrc) (skipn (Z.to_nat (2 * n)) pj)).
    - cbn [length]. apply H_uwrunU.rw_cells_CB0'. lia.
    - cbn [length]. rewrite LF. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact PC4.
    - cbn [length]. rewrite LF, length_skipn. change (Z.of_nat 0) with 0. rewrite Z.add_0_r, Z2Nat.id by lia.
      replace (length pj - Z.to_nat (2 * n))%nat with (length pj - 0 - Z.to_nat (2 * n))%nat by lia. exact PCC4. }
  assert (MU5 : munch [(P, P + 2 * ws)] m m4) by (eapply munch_weaken; [| exact MU4]; subfp).
  apply K; assumption.
Qed.

Lemma dc_ok2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (pj psrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_ws c < 2^30 ->
  0 < c_prv c -> c_prv c + 2 * c_ws c <= 2^64 -> c_prv c mod 2 = 0 ->
  0 <= c_prv cs -> c_prv cs + 2 * c_ws c <= 2^64 -> c_prv cs mod 2 = 0 ->
  apart (c_prv c) (2 * c_ws c) (c_prv cs) (2 * c_ws c) ->
  apart NS 5968 (c_prv c) (2 * c_ws c) -> apart S 5968 (c_prv c) (2 * c_ws c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_prv c) [CB (Z.to_nat (2 * c_ws c)) pj] ->
  rw_cells psegs m (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells c) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)] ->
     rw_cells psegs m1 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
     munch [(c_prv c, c_prv c + 2 * c_ws c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_prv c)) a1' a2' a3' a4' a5' a6' a7' s2 s3
                (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
             (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x1c4))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH WSR P0 PH P2 PS0 PSH PS2 A_PPS A_NSP A_SP NC SC PC PSC K.
  assert (NCh : hide (rw_cells psegs m NS (dc_cells c))) by exact NC.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  dc_unfold NC. dc_unfold SC.
  (* ld a1,112(s1) ; lw a2,72(s5) ; ld a0,112(s0) ; beqz a2 *)
  zstep. zstep. zstep. zstep.
  rewrite eqb_sx32_0.
  unfold hide in NCh, SCh.
  destruct (wrap32 (c_sl cs) =? 0) eqn:BS.
  - (* slid = 0 (+ 0x270): lw a2,172(s1) ; lw a4,44(s5) ; lw a3,80(s0) ; subw ; bltu *)
    zstep. zstep. zstep. zstep. zstep.
    rewrite swrap_sub_sx32, (sx32_small (c_ws c)) by lia.
    rewrite ltu_swrap_ws by lia.
    destruct (wrap32 (c_ss cs - c_ins cs) <? c_ws c) eqn:BL.
    + (* in range: the difference is the count *)
      assert (NE : dc_prev_n cs (c_ws c) = wrap32 (c_ss cs - c_ins cs)).
      { unfold dc_prev_n. cbv zeta. rewrite BS. cbn [negb orb].
        destruct (c_ws c <? wrap32 (c_ss cs - c_ins cs)) eqn:E; [| reflexivity].
        exfalso. apply Z.ltb_lt in E. apply Z.ltb_lt in BL. lia. }
      eapply (dc_ok2_cp Q m F fc) with (S := S) (NS := NS) (P := c_prv c) (Ps := c_prv cs) (ws := c_ws c)
          (n := dc_prev_n cs (c_ws c)) (pj := pj) (psrc := psrc) (c := c) (cs := cs);
        [exact MI | exact WSR | lia | lia | exact P2 | lia | lia | exact PS2 | exact A_PPS | exact A_NSP | exact A_SP
        | rewrite swrap_mod32, NE; reflexivity
        | rewrite NE; pose proof (wrap32_range (c_ss cs - c_ins cs)); apply Z.ltb_lt in BL; lia
        | exact NCh | exact SCh | exact PC | exact PSC | exact K].
    + (* out of range: mv a2,a3 (w_size) *)
      zstep.
      assert (NE : dc_prev_n cs (c_ws c) = c_ws c).
      { unfold dc_prev_n. cbv zeta. rewrite BS. cbn [negb orb].
        destruct (c_ws c <? wrap32 (c_ss cs - c_ins cs)) eqn:E; [reflexivity |].
        apply Z.ltb_ge in E. apply Z.ltb_ge in BL.
        transitivity (wrap32 (c_ss cs - c_ins cs)); [reflexivity | lia]. }
      eapply (dc_ok2_cp Q m F fc) with (S := S) (NS := NS) (P := c_prv c) (Ps := c_prv cs) (ws := c_ws c)
          (n := dc_prev_n cs (c_ws c)) (pj := pj) (psrc := psrc) (c := c) (cs := cs);
        [exact MI | exact WSR | lia | lia | exact P2 | lia | lia | exact PS2 | exact A_PPS | exact A_NSP | exact A_SP
        | rewrite unsigned_lit, Z.mod_small by lia; rewrite NE; reflexivity
        | rewrite NE; lia
        | exact NCh | exact SCh | exact PC | exact PSC | exact K].
  - (* slid <> 0: lw a2,80(s0) ; j *)
    zstep. zstep.
    rewrite (sx32_small (c_ws c)) by lia.
    assert (NE : dc_prev_n cs (c_ws c) = c_ws c) by (unfold dc_prev_n; cbv zeta; rewrite BS; reflexivity).
    eapply (dc_ok2_cp Q m F fc) with (S := S) (NS := NS) (P := c_prv c) (Ps := c_prv cs) (ws := c_ws c)
        (n := dc_prev_n cs (c_ws c)) (pj := pj) (psrc := psrc) (c := c) (cs := cs);
      [exact MI | exact WSR | lia | lia | exact P2 | lia | lia | exact PS2 | exact A_PPS | exact A_NSP | exact A_SP
      | rewrite unsigned_lit, Z.mod_small by lia; rewrite NE; reflexivity
      | rewrite NE; lia
      | exact NCh | exact SCh | exact PC | exact PSC | exact K].
Qed.

(* ===================================================================== *)
(** ** memcpy of [k] bytes at the same offset [o] of two buffers of [K] bytes (each ONE CB cell) *)

(** [k] bytes of [src] at offset [o] laid over [dst] at the same offset (= Deflate.arr_blit on the bytes) *)
Definition blit (dst : list byte) (o : Z) (src : list byte) (k : Z) : list byte :=
  firstn (Z.to_nat o) dst ++ firstn (Z.to_nat k) (skipn (Z.to_nat o) src) ++ skipn (Z.to_nat (o + k)) dst.

Lemma memcpy_blit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sb K o k Da Sa : Z) (dj sj : list byte),
  0 <= D -> D + K < 2^64 -> 0 <= Sb -> Sb + K < 2^64 -> 0 <= o -> 0 <= k -> o + k <= K ->
  apart D K Sb K -> Da = D + o -> Sa = Sb + o ->
  rw_cells psegs m D [CB (Z.to_nat K) dj] -> rw_cells psegs m Sb [CB (Z.to_nat K) sj] -> mem_inv psegs m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(D, D + K)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' D [CB (Z.to_nat K) (blit dj o sj k)] -> rw_cells psegs m' Sb [CB (Z.to_nat K) sj] ->
     evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Da) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Da) (Z_to_bv 64 Sa) (Z_to_bv 64 k) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until sj. intros D0 DH S0 SH O0 K0 OK A_DS EDa ESa DC SC MI KK.
  unfold apart in A_DS. subst Da Sa.
  assert (BLd : length dj = Z.to_nat K) by first [ exact (proj1 (rw_cells_wf _ _ _ DC)) | (pose proof (rw_cells_wf _ _ _ DC) as WF; cbn in WF; tauto) ].
  assert (BLs : length sj = Z.to_nat K) by first [ exact (proj1 (rw_cells_wf _ _ _ SC)) | (pose proof (rw_cells_wf _ _ _ SC) as WF; cbn in WF; tauto) ].
  pose proof DC as DC0. rewrite <- BLd in DC0.
  destruct (H_uwrunU.cb_split3 _ D dj (Z.to_nat o) (Z.to_nat k) DC0 ltac:(lia)) as (DA & DMID & DCC).
  rewrite !Z2Nat.id in DMID by lia. rewrite !Z2Nat.id in DCC by lia.
  clear DC0.
  pose proof (rw_cells_bytes_at _ _ _ _ SC) as BW0. cbn [cells_bytes cbytes] in BW0. rewrite app_nil_r in BW0.
  rewrite <- (firstn_skipn (Z.to_nat o) sj) in BW0. apply bytes_at_app in BW0. destruct BW0 as [_ BW1].
  rewrite length_firstn in BW1.
  replace (Nat.min (Z.to_nat o) (length sj)) with (Z.to_nat o) in BW1 by lia. rewrite Z2Nat.id in BW1 by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat o) sj)) in BW1. apply bytes_at_app in BW1.
  destruct BW1 as [SRCB _].
  eapply (H_uwrunU.memcpy_Z0 Q m F fc) with (D := D + o) (Sr := Sb + o) (n := k)
      (src := firstn (Z.to_nat k) (skipn (Z.to_nat o) sj)) (junk := firstn (Z.to_nat k) (skipn (Z.to_nat o) dj)).
  { lia. } { lia. } { lia. } { lia. } { lia. }
  { exact SRCB. }
  { rewrite length_firstn, length_skipn. lia. }
  { exact DMID. }
  { lia. }
  { exact MI. }
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DM _.
  assert (DA' : rw_cells psegs m' D [CB (Z.to_nat o) (firstn (Z.to_nat o) dj)])
    by (eapply rw_cells_transport; [exact DA | exact MU | exact WM | cbn; lia]).
  assert (DCC' : rw_cells psegs m' (D + o + k)
                   [CB (length dj - Z.to_nat o - Z.to_nat k) (skipn (Z.to_nat o + Z.to_nat k) dj)])
    by (eapply rw_cells_transport; [exact DCC | exact MU | exact WM | cbn; lia]).
  assert (SC' : rw_cells psegs m' Sb [CB (Z.to_nat K) sj])
    by (eapply rw_cells_transport_n; [apply cb_size; lia | exact SC | exact MU | exact WM | cbn [disjoint_from]; lia]).
  assert (DN : rw_cells psegs m' D [CB (Z.to_nat K) (blit dj o sj k)]).
  { unfold blit.
    assert (L1 : length (firstn (Z.to_nat o) dj) = Z.to_nat o) by (rewrite length_firstn; lia).
    assert (L2 : length (firstn (Z.to_nat k) (skipn (Z.to_nat o) sj)) = Z.to_nat k)
      by (rewrite length_firstn, length_skipn; lia).
    replace (Z.to_nat K)
      with (length (firstn (Z.to_nat o) dj ++ firstn (Z.to_nat k) (skipn (Z.to_nat o) sj) ++ skipn (Z.to_nat (o + k)) dj))
      by (rewrite !length_app, L1, L2, length_skipn; lia).
    apply H_uwrunU.cb_merge3.
    - rewrite L1. exact DA'.
    - rewrite L1, L2, Z2Nat.id by lia. exact DM.
    - rewrite L1, L2, length_skipn, !Z2Nat.id by lia.
      replace (Z.to_nat (o + k)) with (Z.to_nat o + Z.to_nat k)%nat by lia.
      replace (length dj - (Z.to_nat o + Z.to_nat k))%nat with (length dj - Z.to_nat o - Z.to_nat k)%nat by lia.
      exact DCC'. }
  eapply KK; [eapply munch_weaken; [| exact MU]; subfp | exact WM | exact MI' | exact DN | exact SC'].
Qed.

(* ===================================================================== *)
(** ** Piece 3 (+ 0x2a0 -> + 0x2c0): head, whole *)

Lemma dc_ok3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (hj hsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_hs c < 2^30 ->
  0 < c_hd c -> c_hd c + 2 * c_hs c <= 2^64 -> c_hd c mod 2 = 0 ->
  0 <= c_hd cs -> c_hd cs + 2 * c_hs c <= 2^64 -> c_hd cs mod 2 = 0 ->
  apart (c_hd c) (2 * c_hs c) (c_hd cs) (2 * c_hs c) ->
  apart NS 5968 (c_hd c) (2 * c_hs c) -> apart S 5968 (c_hd c) (2 * c_hs c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj] ->
  rw_cells psegs m (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells c) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     rw_cells psegs m1 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     munch [(c_hd c, c_hd c + 2 * c_hs c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2c0))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_hd c)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2c0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH HSR H0 HH H2 HS0 HSH HS2 A_HHS A_NSH A_SH NC SC HC HSC K.
  unfold apart in A_HHS, A_NSH, A_SH.
  assert (NCh : hide (rw_cells psegs m NS (dc_cells c))) by exact NC.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  assert (HCh : hide (rw_cells psegs m (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj])) by exact HC.
  assert (HSCh : hide (rw_cells psegs m (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])) by exact HSC.
  clear HC HSC.
  dc_unfold NC. dc_unfold SC.
  (* ld a0,120(s0) ; ld a1,120(s1) ; or ; and ; bnez (trap) *)
  zstep. zstep. zstep. zstep. zstep.
  br_f_by BT ltac:(apply BT; apply land_lor1_even; lia). try clear BT.
  (* lwu a2,132(s0) ; sll a2,a2,1 ; jal memcpy *)
  zstep. zstep. zstep.
  rewrite (zx32_small (c_hs c)) by lia. rewrite (unsigned_lit (c_hs c)) by lia.
  rewrite (Z.shiftl_mul_pow2 (c_hs c) 1) by lia.
  replace (c_hs c * 2 ^ 1) with (2 * c_hs c) by lia.
  clear NC SC. unfold hide in NCh, SCh, HCh, HSCh.
  pose proof (rw_cells_bytes_at _ _ _ _ HSCh) as SRCB. cbn [cells_bytes cbytes] in SRCB. rewrite app_nil_r in SRCB.
  eapply (H_uwrunU.memcpy_Z0 Q m F fc) with (D := c_hd c) (Sr := c_hd cs) (n := 2 * c_hs c) (src := hsrc) (junk := hj).
  { lia. } { lia. } { lia. } { lia. } { lia. }
  { exact SRCB. }
  { pose proof (rw_cells_wf _ _ _ HSCh) as WF. cbn in WF. tauto. }
  { exact HCh. }
  { lia. }
  { exact MI. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 HC4 _.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x2c0)%Z))) by lia.
  assert (NC4 : rw_cells psegs m4 NS (dc_cells c))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact NCh | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  assert (HSC4 : rw_cells psegs m4 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n; [apply cb_size; lia | exact HSCh | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]).
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Piece 4 (+ 0x2c0 -> + 0x304): pending_out rebased onto the copy's pending_buf behind the two UBSan pointer
    checks, stored, and the pending run copied at its offset *)

(** the copy's record with pending_out replaced *)
Definition dc_po (c : dcs) (po : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) po (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

Lemma dc_ok4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (bj bsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_lb c < 2^30 ->
  0 < c_pb c -> c_pb c + 4 * c_lb c < 2^64 -> 0 <= c_pb cs -> c_pb cs + 4 * c_lb c < 2^64 ->
  0 <= c_po cs - c_pb cs -> 0 <= c_pn cs -> c_po cs - c_pb cs + c_pn cs <= 4 * c_lb c ->
  apart (c_pb c) (4 * c_lb c) (c_pb cs) (4 * c_lb c) -> apart NS 5968 (c_pb c) (4 * c_lb c) ->
  apart S 5968 (c_pb c) (4 * c_lb c) -> apart NS 5968 S 5968 -> apart NS 5968 (c_pb cs) (4 * c_lb c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bj] ->
  rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells (dc_po c (c_pb c + (c_po cs - c_pb cs)))) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_pb c) [CB (Z.to_nat (4 * c_lb c)) (blit bj (c_po cs - c_pb cs) bsrc (c_pn cs))] ->
     rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
     munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x304))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS) (Z_to_bv 64 S)
                (Z_to_bv 64 (c_pb c + (c_po cs - c_pb cs))) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x304))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x2c0))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH LBR B0 BH PB0 PBH O0 PN0 OPN A_BBS A_NSB A_SB A_NSS A_NSBS NC SC BC BSC K.
  unfold apart in A_BBS, A_NSB, A_SB, A_NSS, A_NSBS.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  assert (BCh : hide (rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bj])) by exact BC.
  assert (BSCh : hide (rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])) by exact BSC.
  clear BC BSC.
  (*            NS's record in three facts, the middle hidden (this piece reads / writes NS + 16, + 32 only); of S's record
     only the first run stays visible for the loads (SCh carries the whole record) *)
  destruct (dc_split3 _ _ _ NC) as (NCp & NCb & NCq). clear NC.
  unfold dc_pre in NCp. unfold dc_post in NCq.
  assert (NCbh : hide (rw_cells psegs m (NS + 176) (dc_big c))) by exact NCb. clear NCb.
  destruct (dc_split3 _ _ _ SC) as (SCp & _ & _). clear SC.
  unfold dc_pre in SCp.
  pose proof (munch_refl [(NS, NS + 176)] m) as MUr.
  (* ld a0,16(s1) ; ld a2,32(s1) ; ld a1,16(s0) ; sub ; add ; snez ; seqz ; beq (trap) *)
  do 3 zstep. do 3 zstep. do 1 zstep.
  replace (0 <? c_pb c) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (c_po cs + - c_pb cs + c_pb c <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [Z.b2z].
  zstep. br_f B1. try clear B1.
  (* sltu a1,a0,a1 ; slti a2,a2,0 ; xor ; xori ; beqz (trap) *)
  do 4 zstep.
  replace (c_po cs + - c_pb cs + c_pb c <? c_pb c) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite (lxor_sign_lt (c_po cs + - c_pb cs)) by lia.
  cbn [Z.b2z Z.lxor Pos.lxor].
  zstep. br_f B2. try clear B2.
  replace (c_po cs + - c_pb cs + c_pb c) with (c_pb c + (c_po cs - c_pb cs)) by lia.
  (* sd a0,32(s0) ; ld a1,32(s1) ; ld a2,40(s1) ; jal memcpy *)
  do 4 zstep.
  unfold hide in SCh, BCh, BSCh.
  (*            the hidden middle across the run's one store (NS + 32), then NS's record back into one fact *)
  lazymatch goal with MUa : munch [(NS, NS + 176)] m ?M, WMa : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    unfold hide in NCbh;
    assert (NCb2 : rw_cells psegs M (NS + 176) (dc_big c))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCbh | exact MUa | exact WMa | cbn [disjoint_from]; clear - N0 NH; lia]);
    pose proof (dc_merge3 M NS (dc_po c (c_pb c + (c_po cs - c_pb cs))) NCp NCb2 NCq) as NC
  end.
  clear NCp NCb2 NCq NCbh MUr SCp.
  lazymatch goal with MU' : munch _ m ?M, WM' : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    assert (BC2 : rw_cells psegs M (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bj])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    assert (BSC2 : rw_cells psegs M (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BSCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    change (rw_cells psegs M NS (dc_cells (dc_po c (c_pb c + (c_po cs - c_pb cs))))) in NC;
    eapply (memcpy_blit Q M F fc) with (D := c_pb c) (Sb := c_pb cs) (K := 4 * c_lb c) (o := c_po cs - c_pb cs)
      (k := c_pn cs) (Da := c_pb c + (c_po cs - c_pb cs)) (Sa := c_po cs) (dj := bj) (sj := bsrc)
  end.
  { lia. } { lia. } { lia. } { lia. } { lia. } { lia. } { lia. }
  { unfold apart. lia. }
  { reflexivity. }
  { lia. }
  { exact BC2. }
  { exact BSC2. }
  { assumption. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 BC4 BSC4.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x304)%Z))) by lia.
  clear BC2 BSC2.
  lazymatch type of MU4 with munch _ ?M m4 =>
  lazymatch goal with MU' : munch _ m M, WM' : wmono _ m M |- _ =>
    assert (NC4 : rw_cells psegs m4 NS (dc_cells (dc_po c (c_pb c + (c_po cs - c_pb cs)))))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]);
    assert (MU5 : munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m4)
      by (clear - MU' MU4;
          eapply munch_trans; [eapply munch_weaken; [| exact MU']; subfp | eapply munch_weaken; [| exact MU4]; subfp]);
    assert (WM5 : wmono psegs m m4) by (clear - WM' WM4; eapply wmono_trans; [exact WM' | exact WM4])
  end end.
  assert (SC4 : rw_cells psegs m4 S (dc_cells cs))
    by (eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU5 | exact WM5 | cbn [disjoint_from]; lia]).
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** Piece 5 (+ 0x304 -> the epilogue at + 0x6c): sym_buf rebased onto the copy's pending_buf (two checks), stored, the
    symbol run copied at offset lit_bufsize, the three dyn_tree pointers, a0 = Z_OK *)

(** the copy's record when deflateCopy returns Z_OK (pending_out as piece 4 left it) *)
Definition dc_ok5c (c : dcs) (NS : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (NS + 212) (NS + 2504) (NS + 2748)
         (c_lb c + c_pb c).

Lemma dc_ok5 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (S NS : Z) (bk bsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 1 <= c_lb c < 2^30 ->
  0 < c_pb c -> c_pb c + 4 * c_lb c < 2^64 -> 0 <= c_pb cs -> c_pb cs + 4 * c_lb c < 2^64 ->
  c_sb cs = c_pb cs + c_lb c -> 0 <= c_sn cs -> c_lb c + c_sn cs <= 4 * c_lb c ->
  apart (c_pb c) (4 * c_lb c) (c_pb cs) (4 * c_lb c) -> apart NS 5968 (c_pb c) (4 * c_lb c) ->
  apart S 5968 (c_pb c) (4 * c_lb c) -> apart NS 5968 S 5968 -> apart NS 5968 (c_pb cs) (4 * c_lb c) ->
  rw_cells psegs m NS (dc_cells c) -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bk] ->
  rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells (dc_ok5c c NS)) -> rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_pb c) [CB (Z.to_nat (4 * c_lb c)) (blit bk (c_lb c) bsrc (c_sn cs))] ->
     rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
     munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x338))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS)
                (Z_to_bv 64 (NS + 2047)) (Z_to_bv 64 0) (Z_to_bv 64 (NS + 212)) (Z_to_bv 64 (NS + 2504))
                (Z_to_bv 64 (NS + 2748)) a4' a5' a6' a7' s2 s3 (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888))
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x6c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
             (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x304))) fc None m (seg_rom psegs)).
Proof.
  intros until cs. intros MI S0 SH N0 NH LBR B0 BH PB0 PBH ESB SN0 SNR A_BBS A_NSB A_SB A_NSS A_NSBS NC SC BC BSC K.
  unfold apart in A_BBS, A_NSB, A_SB, A_NSS, A_NSBS.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (SCh : hide (rw_cells psegs m S (dc_cells cs))) by exact SC.
  assert (BCh : hide (rw_cells psegs m (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bk])) by exact BC.
  assert (BSCh : hide (rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])) by exact BSC.
  clear BC BSC.
  (*            NS's record in three facts, the middle hidden (this run: NS + 16, + 5888 .. + 5900); of S's record only the
     last run stays visible for the loads (SCh carries the whole record) *)
  destruct (dc_split3 _ _ _ NC) as (NCp & NCb & NCq). clear NC.
  unfold dc_pre in NCp. unfold dc_post in NCq.
  assert (NCbh : hide (rw_cells psegs m (NS + 176) (dc_big c))) by exact NCb. clear NCb.
  destruct (dc_split3 _ _ _ SC) as (_ & _ & SCq). clear SC.
  unfold dc_post in SCq.
  pose proof (munch_refl [(NS + 5888, NS + 5968)] m) as MUr.
  (* lwu a0,8(s4) ; ld a1,16(s0) ; add ; bltu (trap) *)
  do 3 zstep. rewrite (Z.mod_small (c_lb c) 4294967296) by lia.
  zstep. br_f B3. try clear B3.
  (* snez a1,a1 ; seqz a2,a0 ; xor ; beqz (trap) *)
  do 3 zstep.
  replace (0 <? c_pb c) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (c_lb c + c_pb c <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [Z.b2z Z.lxor Pos.lxor].
  zstep. br_f B4. try clear B4.
  (* sd a0,0(s4) ; ld a1,0(s5) ; lwu a2,12(s5) ; addi s1,s0,2047 ; jal memcpy *)
  do 5 zstep.
  rewrite (zx32_small (c_sn cs)) by lia.
  unfold hide in SCh, BCh, BSCh.
  (*            the hidden middle across the run's store (NS + 5888), then NS's record back into one fact *)
  lazymatch goal with MUa : munch [(NS + 5888, NS + 5968)] m ?M, WMa : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    unfold hide in NCbh;
    assert (NCb2 : rw_cells psegs M (NS + 176) (dc_big c))
      by (eapply rw_cells_transport_n with (n := 5712);
          [exact (dc_big_size c) | exact NCbh | exact MUa | exact WMa | cbn [disjoint_from]; clear - N0 NH; lia]);
    pose proof (dc_merge3 M NS (dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c)
                                (c_dd c) (c_bd c) (c_lb c + c_pb c)) NCp NCb2 NCq) as NC
  end.
  clear NCp NCb2 NCq NCbh MUr SCq.
  lazymatch goal with MU' : munch _ m ?M, WM' : wmono _ m ?M |- evt _ _ (MS _ _ _ _ _ ?M _) =>
    assert (BC2 : rw_cells psegs M (c_pb c) [CB (Z.to_nat (4 * c_lb c)) bk])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    assert (BSC2 : rw_cells psegs M (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
      by (eapply rw_cells_transport_n; [apply cb_size; lia | exact BSCh | exact MU' | exact WM' | cbn [disjoint_from]; lia]);
    eapply (memcpy_blit Q M F fc) with (D := c_pb c) (Sb := c_pb cs) (K := 4 * c_lb c) (o := c_lb c)
      (k := c_sn cs) (Da := c_lb c + c_pb c) (Sa := c_sb cs) (dj := bk) (sj := bsrc)
  end.
  { lia. } { lia. } { lia. } { lia. } { lia. } { lia. } { lia. }
  { unfold apart. lia. }
  { lia. }
  { lia. }
  { exact BC2. }
  { exact BSC2. }
  { assumption. }
  intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 MU4 WM4 MI4 BC4 BSC4.
  rewrite (ret_pc_even (symaddr ((SymR2U.s_deflateCopy + 0x338)%Z))) by lia.
  clear BC2 BSC2.
  lazymatch type of MU4 with munch _ ?M m4 =>
  lazymatch goal with MU' : munch _ m M, WM' : wmono _ m M |- _ =>
    change (rw_cells psegs M NS (dc_cells (dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c)
                                                   (c_dd c) (c_bd c) (c_lb c + c_pb c)))) in NC;
    assert (NC4 : rw_cells psegs m4 NS (dc_cells (dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c)
                                                          (c_ld c) (c_dd c) (c_bd c) (c_lb c + c_pb c))))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact NC | exact MU4 | exact WM4 | cbn [disjoint_from]; lia]);
    assert (MU5 : munch [(NS, NS + 5968); (c_pb c, c_pb c + 4 * c_lb c)] m m4)
      by (clear - MU' MU4;
          eapply munch_trans; [eapply munch_weaken; [| exact MU']; subfp | eapply munch_weaken; [| exact MU4]; subfp]);
    assert (WM5 : wmono psegs m m4) by (clear - WM' WM4; eapply wmono_trans; [exact WM' | exact WM4]);
    clear NC MU' WM' MU4 WM4
  end end.
  (*            this run stores the three tree pointers at NS + 2904 / 2928 / 2952 (inside the middle run): NS's record in
     five facts, the two blank runs CB 2728 / CB 2880 hidden, carried by size, then merged back *)
  destruct (dc_split3 _ _ _ NC4) as (N4p & N4b & N4q). clear NC4.
  destruct (dc_big_split _ _ _ N4b) as (K7 & N4m & K11). clear N4b.
  unfold dc_pre in N4p. dc_unfold N4p. unfold dc_post in N4q. dc_unfold N4q. unfold dc_mid in N4m. dc_unfold N4m.
  dc_unfold K7. dc_unfold K11.
  replace (NS + 176 + 2728) with (NS + 2904) in N4m by lia.
  replace (NS + 176 + 2832) with (NS + 3008) in K11 by lia.
  match type of K7 with ?T => change (hide T) in K7 end.
  match type of K11 with ?T => change (hide T) in K11 end.
  pose proof (munch_refl [(NS + 2904, NS + 3008)] m4) as MUr2.
  pose proof (wmono_refl psegs m4) as WMr2.
  (* li a0,0 ; addi a1,s0,212 ; addi a2,s1,457 ; addi a3,s1,701 ; three sd ; j + 0x6c *)
  do 3 zstep. do 3 zstep. do 2 zstep.
  lazymatch goal with MUb : munch [(NS + 2904, NS + 3008)] m4 ?M5, WMb : wmono _ m4 ?M5 |- evt _ _ (MS _ _ _ _ _ ?M5 _) =>
    unfold hide in K7, K11;
    assert (K7' : rw_cells psegs M5 (NS + 176) [CB 2728 (c_b7 c)])
      by (eapply rw_cells_transport_n with (n := 2728);
          [vm_compute; reflexivity | exact K7 | exact MUb | exact WMb | cbn [disjoint_from]; clear - N0 NH; lia]);
    assert (K11' : rw_cells psegs M5 (NS + 3008) [CB 2880 (c_b11 c)])
      by (eapply rw_cells_transport_n with (n := 2880);
          [vm_compute; reflexivity | exact K11 | exact MUb | exact WMb | cbn [disjoint_from]; clear - N0 NH; lia]);
    pose proof (dc_big_merge M5 (NS + 176) (dc_ok5c c NS) K7'
                  ltac:(replace (NS + 176 + 2728) with (NS + 2904) by lia; exact N4m)
                  ltac:(replace (NS + 176 + 2832) with (NS + 3008) by lia; exact K11')) as N4b';
    pose proof (dc_merge3 M5 NS (dc_ok5c c NS) N4p N4b' N4q) as NC4
  end.
  clear N4p N4m N4q K7 K11 K7' K11' N4b' MUr2 WMr2.
  lazymatch goal with MU' : munch _ m ?M5, WM' : wmono _ m ?M5 |- evt _ _ (MS _ _ _ _ _ ?M5 _) =>
    change (rw_cells psegs M5 NS (dc_cells (dc_ok5c c NS))) in NC4;
    assert (SC5 : rw_cells psegs M5 S (dc_cells cs))
      by (eapply rw_cells_transport_n with (n := 5968);
          [rewrite dc_cells_size; reflexivity | exact SCh | exact MU' | exact WM' | cbn [disjoint_from]; lia])
  end.
  (* BC4 / BSC4 were carried across the three stores by the stepper *)
  apply K; assumption.
Qed.

(* ===================================================================== *)
(** ** The success path whole (+ 0x164 -> the epilogue at + 0x6c): the five pieces chained. GENERATED by
                            (            ): the transports between the pieces come from one region table. *)

Lemma apart_sym : forall a n b k, apart a n b k -> apart b k a n.
Proof. unfold apart. intros. lia. Qed.

(** the regions deflateCopy writes (dest's z_stream, the copy, its four arrays) apart from each other and from the
    regions it reads (the source's z_stream, its state, its four arrays) *)
Definition dc_ap14 (pd NS W P H B pv S Ws Ps Hs Bs ws2 hs2 lb4 : Z) : Prop :=
  apart pd 112 NS 5968 /\ apart pd 112 W ws2 /\ apart pd 112 P ws2
  /\ apart pd 112 H hs2 /\ apart pd 112 B lb4 /\ apart NS 5968 W ws2
  /\ apart NS 5968 P ws2 /\ apart NS 5968 H hs2 /\ apart NS 5968 B lb4
  /\ apart W ws2 P ws2 /\ apart W ws2 H hs2 /\ apart W ws2 B lb4
  /\ apart P ws2 H hs2 /\ apart P ws2 B lb4 /\ apart H hs2 B lb4
  /\ apart pd 112 pv 112 /\ apart pd 112 S 5968 /\ apart pd 112 Ws ws2
  /\ apart pd 112 Ps ws2 /\ apart pd 112 Hs hs2 /\ apart pd 112 Bs lb4
  /\ apart NS 5968 pv 112 /\ apart NS 5968 S 5968 /\ apart NS 5968 Ws ws2
  /\ apart NS 5968 Ps ws2 /\ apart NS 5968 Hs hs2 /\ apart NS 5968 Bs lb4
  /\ apart W ws2 pv 112 /\ apart W ws2 S 5968 /\ apart W ws2 Ws ws2
  /\ apart W ws2 Ps ws2 /\ apart W ws2 Hs hs2 /\ apart W ws2 Bs lb4
  /\ apart P ws2 pv 112 /\ apart P ws2 S 5968 /\ apart P ws2 Ws ws2
  /\ apart P ws2 Ps ws2 /\ apart P ws2 Hs hs2 /\ apart P ws2 Bs lb4
  /\ apart H hs2 pv 112 /\ apart H hs2 S 5968 /\ apart H hs2 Ws ws2
  /\ apart H hs2 Ps ws2 /\ apart H hs2 Hs hs2 /\ apart H hs2 Bs lb4
  /\ apart B lb4 pv 112 /\ apart B lb4 S 5968 /\ apart B lb4 Ws ws2
  /\ apart B lb4 Ps ws2 /\ apart B lb4 Hs hs2 /\ apart B lb4 Bs lb4.

(** the copy's record when deflateCopy returns Z_OK *)
Definition dc_fin14 (c cs : dcs) (pd B NS : Z) : dcs :=
  dc_set c pd B (B + (c_po cs - c_pb cs)) (c_win c) (c_prv c) (c_hd c) (NS + 212) (NS + 2504) (NS + 2748)
         (c_lb c + B).

Local Ltac dsimp := try unfold dc_ok1c; try unfold dc_po; try unfold dc_ok5c; try unfold dc_set;
  cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a c_ss c_b7 c_ld
       c_b8 c_dd c_b9 c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14].
Local Ltac sg := first [ assumption | (apply apart_sym; assumption)
                       | (dsimp; first [ assumption | (apply apart_sym; assumption) | lia ]) ].
Local Ltac subfp2 := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; try unfold dc_ok1c in *; try unfold dc_po in *; try unfold dc_ok5c in *; try unfold dc_set in *;
  cbn [outside c_pb c_ws c_win c_prv c_hd c_hs c_lb] in *; repeat match goal with |- _ /\ _ => split end;
  try exact I; lia.

Lemma dc_ok : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS B za zf opq : Z) (z0 z1 pdj wj wsrc pj psrc hj hsrc bj bsrc : list byte) (c cs : dcs),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 ->
  0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 < B ->
  1 <= c_ws c < 2^30 -> 1 <= c_hs c < 2^30 -> 1 <= c_lb c < 2^30 ->
  0 < c_win c -> c_win c + 2 * c_ws c <= 2^64 -> 0 <= c_win cs -> c_win cs + 2 * c_ws c <= 2^64 ->
  0 <= c_hw cs <= 2 * c_ws c ->
  0 < c_prv c -> c_prv c + 2 * c_ws c <= 2^64 -> c_prv c mod 2 = 0 ->
  0 <= c_prv cs -> c_prv cs + 2 * c_ws c <= 2^64 -> c_prv cs mod 2 = 0 ->
  0 < c_hd c -> c_hd c + 2 * c_hs c <= 2^64 -> c_hd c mod 2 = 0 ->
  0 <= c_hd cs -> c_hd cs + 2 * c_hs c <= 2^64 -> c_hd cs mod 2 = 0 ->
  B + 4 * c_lb c < 2^64 -> 0 <= c_pb cs -> c_pb cs + 4 * c_lb c < 2^64 ->
  0 <= c_po cs - c_pb cs -> 0 <= c_pn cs -> c_po cs - c_pb cs + c_pn cs <= 4 * c_lb c ->
  c_sb cs = c_pb cs + c_lb c -> 0 <= c_sn cs -> c_lb c + c_sn cs <= 4 * c_lb c ->
  dc_ap14 pd NS (c_win c) (c_prv c) (c_hd c) B pv S (c_win cs) (c_prv cs) (c_hd cs) (c_pb cs)
          (2 * c_ws c) (2 * c_hs c) (4 * c_lb c) ->
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) ->
  rw_cells psegs m pd [CB 112 pdj] ->
  rw_cells psegs m NS (dc_cells c) ->
  rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m (c_win c) [CB (Z.to_nat (2 * c_ws c)) wj] ->
  rw_cells psegs m (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
  rw_cells psegs m (c_prv c) [CB (Z.to_nat (2 * c_ws c)) pj] ->
  rw_cells psegs m (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
  rw_cells psegs m (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj] ->
  rw_cells psegs m (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
  rw_cells psegs m B [CB (Z.to_nat (4 * c_lb c)) bj] ->
  rw_cells psegs m (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 ->
     rw_cells psegs m1 NS (dc_cells (dc_fin14 c cs pd B NS)) ->
     rw_cells psegs m1 pd (zs_cells z0 NS za zf opq z1) ->
     rw_cells psegs m1 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)] ->
     rw_cells psegs m1 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)] ->
     rw_cells psegs m1 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     rw_cells psegs m1 B [CB (Z.to_nat (4 * c_lb c)) (blit (blit bj (c_po cs - c_pb cs) bsrc (c_pn cs)) (c_lb c) bsrc (c_sn cs))] ->
     rw_cells psegs m1 pv (zs_cells z0 S za zf opq z1) ->
     rw_cells psegs m1 S (dc_cells cs) ->
     rw_cells psegs m1 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc] ->
     rw_cells psegs m1 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc] ->
     rw_cells psegs m1 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc] ->
     rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc] ->
     munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m m1 ->
     wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x338))) sp gp tp t0' t1' t2' (Z_to_bv 64 NS)
                (Z_to_bv 64 (NS + 2047)) (Z_to_bv 64 0) (Z_to_bv 64 (NS + 212)) (Z_to_bv 64 (NS + 2504))
                (Z_to_bv 64 (NS + 2748)) a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 pd)
                (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (S + 5888)) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x6c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 pd) (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateCopy + 0x164))) fc None m (seg_rom psegs)).
Proof.
  intros until cs.
  intros MI PV0 PVH PD0 PDH PD8 S0 SH N0 NH B0 WSR HSR LBR W0 WH WS0 WSH HWR P0 PH P2 PS0 PSH PS2
    H0 HH H2 HS0 HSH HS2 BH PB0 PBH O0 PN0 OPN ESB SN0 SNR AP
    C0_pv C0_pd C0_NS C0_S C0_W C0_Ws C0_P C0_Ps C0_H C0_Hs C0_B C0_Bs K.
  destruct AP as (A_pd_NS & A_pd_W & A_pd_P & A_pd_H & A_pd_B & A_NS_W & A_NS_P & A_NS_H & A_NS_B & A_W_P & A_W_H & A_W_B & A_P_H & A_P_B & A_H_B & A_pd_pv & A_pd_S & A_pd_Ws & A_pd_Ps & A_pd_Hs & A_pd_Bs & A_NS_pv & A_NS_S & A_NS_Ws & A_NS_Ps & A_NS_Hs & A_NS_Bs & A_W_pv & A_W_S & A_W_Ws & A_W_Ps & A_W_Hs & A_W_Bs & A_P_pv & A_P_S & A_P_Ws & A_P_Ps & A_P_Hs & A_P_Bs & A_H_pv & A_H_S & A_H_Ws & A_H_Ps & A_H_Hs & A_H_Bs & A_B_pv & A_B_S & A_B_Ws & A_B_Ps & A_B_Hs & A_B_Bs).
  assert (BR : 0 < B < 2^64) by lia.
  assert (PR : 0 < c_prv c < 2^64) by lia. assert (HR : 0 < c_hd c < 2^64) by lia.
  (* ---- dc_ok1 ---- *)
  eapply (dc_ok1 Q) with (pv := pv) (pd := pd) (S := S) (NS := NS) (B := B) (za := za) (zf := zf) (opq := opq) (z0 := z0) (z1 := z1) (pdj := pdj) (wj := wj) (wsrc := wsrc) (c := c) (cs := cs); [ sg .. | idtac ].
  intros m1 w1_0 w1_1 w1_2 w1_3 w1_4 w1_5 w1_6 w1_7 w1_8 w1_9 w1_10 w1_11 w1_12 w1_13 MI1 C1_pd C1_NS C1_W C1_pv C1_S C1_Ws MU1 WM1.
  clear C0_pv.
  clear C0_pd.
  clear C0_NS.
  clear C0_S.
  clear C0_W.
  clear C0_Ws.
  assert (C1_P : rw_cells psegs m1 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) pj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_P | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_P A_NS_P A_W_P; unfold apart in *; lia]).
  clear C0_P.
  assert (C1_Ps : rw_cells psegs m1 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_Ps | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_Ps A_NS_Ps A_W_Ps; unfold apart in *; lia]).
  clear C0_Ps.
  assert (C1_H : rw_cells psegs m1 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_H | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_H A_NS_H A_W_H; unfold apart in *; lia]).
  clear C0_H.
  assert (C1_Hs : rw_cells psegs m1 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_Hs | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_Hs A_NS_Hs A_W_Hs; unfold apart in *; lia]).
  clear C0_Hs.
  assert (C1_B : rw_cells psegs m1 B [CB (Z.to_nat (4 * c_lb c)) bj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_B | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_B A_NS_B A_W_B; unfold apart in *; lia]).
  clear C0_B.
  assert (C1_Bs : rw_cells psegs m1 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C0_Bs | exact MU1 | exact WM1
        | cbn [disjoint_from]; dsimp; clear - A_pd_Bs A_NS_Bs A_W_Bs; unfold apart in *; lia]).
  clear C0_Bs.
  (* ---- dc_ok2 ---- *)
  eapply (dc_ok2 Q) with (S := S) (NS := NS) (pj := pj) (psrc := psrc) (c := (dc_ok1c c pd B)) (cs := cs); [ sg .. | idtac ].
  intros m2 w2_0 w2_1 w2_2 w2_3 w2_4 w2_5 w2_6 w2_7 w2_8 w2_9 w2_10 w2_11 w2_12 w2_13 MI2 C2_NS C2_S C2_P C2_Ps MU2 WM2.
  clear C1_NS.
  clear C1_S.
  clear C1_P.
  clear C1_Ps.
  assert (C2_pv : rw_cells psegs m2 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C1_pv | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_pv; unfold apart in *; lia]).
  clear C1_pv.
  assert (C2_pd : rw_cells psegs m2 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C1_pd | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_pd_P; unfold apart in *; lia]).
  clear C1_pd.
  assert (C2_W : rw_cells psegs m2 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_W | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_W_P; unfold apart in *; lia]).
  clear C1_W.
  assert (C2_Ws : rw_cells psegs m2 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_Ws | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_Ws; unfold apart in *; lia]).
  clear C1_Ws.
  assert (C2_H : rw_cells psegs m2 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_H | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_H; unfold apart in *; lia]).
  clear C1_H.
  assert (C2_Hs : rw_cells psegs m2 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_Hs | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_Hs; unfold apart in *; lia]).
  clear C1_Hs.
  assert (C2_B : rw_cells psegs m2 B [CB (Z.to_nat (4 * c_lb c)) bj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_B | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_B; unfold apart in *; lia]).
  clear C1_B.
  assert (C2_Bs : rw_cells psegs m2 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C1_Bs | exact MU2 | exact WM2
        | cbn [disjoint_from]; dsimp; clear - A_P_Bs; unfold apart in *; lia]).
  clear C1_Bs.
  (* ---- dc_ok3 ---- *)
  eapply (dc_ok3 Q) with (S := S) (NS := NS) (hj := hj) (hsrc := hsrc) (c := (dc_ok1c c pd B)) (cs := cs); [ sg .. | idtac ].
  intros m3 w3_0 w3_1 w3_2 w3_3 w3_4 w3_5 w3_6 w3_7 w3_8 w3_9 w3_10 w3_11 w3_12 w3_13 MI3 C3_NS C3_S C3_H C3_Hs MU3 WM3.
  clear C2_NS.
  clear C2_S.
  clear C2_H.
  clear C2_Hs.
  assert (C3_pv : rw_cells psegs m3 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C2_pv | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_pv; unfold apart in *; lia]).
  clear C2_pv.
  assert (C3_pd : rw_cells psegs m3 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C2_pd | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_pd_H; unfold apart in *; lia]).
  clear C2_pd.
  assert (C3_W : rw_cells psegs m3 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_W | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_W_H; unfold apart in *; lia]).
  clear C2_W.
  assert (C3_Ws : rw_cells psegs m3 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_Ws | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_Ws; unfold apart in *; lia]).
  clear C2_Ws.
  assert (C3_P : rw_cells psegs m3 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_P | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_P_H; unfold apart in *; lia]).
  clear C2_P.
  assert (C3_Ps : rw_cells psegs m3 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_Ps | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_Ps; unfold apart in *; lia]).
  clear C2_Ps.
  assert (C3_B : rw_cells psegs m3 B [CB (Z.to_nat (4 * c_lb c)) bj])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_B | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_B; unfold apart in *; lia]).
  clear C2_B.
  assert (C3_Bs : rw_cells psegs m3 (c_pb cs) [CB (Z.to_nat (4 * c_lb c)) bsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C2_Bs | exact MU3 | exact WM3
        | cbn [disjoint_from]; dsimp; clear - A_H_Bs; unfold apart in *; lia]).
  clear C2_Bs.
  (* ---- dc_ok4 ---- *)
  eapply (dc_ok4 Q) with (S := S) (NS := NS) (bj := bj) (bsrc := bsrc) (c := (dc_ok1c c pd B)) (cs := cs); [ sg .. | idtac ].
  intros m4 w4_0 w4_1 w4_2 w4_3 w4_4 w4_5 w4_6 w4_7 w4_8 w4_9 w4_10 w4_11 w4_12 w4_13 MI4 C4_NS C4_S C4_B C4_Bs MU4 WM4.
  clear C3_NS.
  clear C3_S.
  clear C3_B.
  clear C3_Bs.
  assert (C4_pv : rw_cells psegs m4 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C3_pv | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_pv A_B_pv; unfold apart in *; lia]).
  clear C3_pv.
  assert (C4_pd : rw_cells psegs m4 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C3_pd | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_pd_NS A_pd_B; unfold apart in *; lia]).
  clear C3_pd.
  assert (C4_W : rw_cells psegs m4 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_W | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_W A_W_B; unfold apart in *; lia]).
  clear C3_W.
  assert (C4_Ws : rw_cells psegs m4 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_Ws | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ws A_B_Ws; unfold apart in *; lia]).
  clear C3_Ws.
  assert (C4_P : rw_cells psegs m4 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_P | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_P A_P_B; unfold apart in *; lia]).
  clear C3_P.
  assert (C4_Ps : rw_cells psegs m4 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_Ps | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ps A_B_Ps; unfold apart in *; lia]).
  clear C3_Ps.
  assert (C4_H : rw_cells psegs m4 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_H | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_H A_H_B; unfold apart in *; lia]).
  clear C3_H.
  assert (C4_Hs : rw_cells psegs m4 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C3_Hs | exact MU4 | exact WM4
        | cbn [disjoint_from]; dsimp; clear - A_NS_Hs A_B_Hs; unfold apart in *; lia]).
  clear C3_Hs.
  (* ---- dc_ok5 ---- *)
  eapply (dc_ok5 Q) with (S := S) (NS := NS) (bk := blit bj (c_po cs - c_pb cs) bsrc (c_pn cs)) (bsrc := bsrc) (c := (dc_po (dc_ok1c c pd B) (c_pb (dc_ok1c c pd B) + (c_po cs - c_pb cs)))) (cs := cs); [ sg .. | idtac ].
  intros m5 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 MI5 C5_NS C5_S C5_B C5_Bs MU5 WM5.
  clear C4_NS.
  clear C4_S.
  clear C4_B.
  clear C4_Bs.
  assert (C5_pv : rw_cells psegs m5 pv (zs_cells z0 S za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C4_pv | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_pv A_B_pv; unfold apart in *; lia]).
  clear C4_pv.
  assert (C5_pd : rw_cells psegs m5 pd (zs_cells z0 NS za zf opq z1))
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact C4_pd | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_pd_NS A_pd_B; unfold apart in *; lia]).
  clear C4_pd.
  assert (C5_W : rw_cells psegs m5 (c_win c) [CB (Z.to_nat (2 * c_ws c)) (over (c_hw cs) wsrc wj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_W | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_W A_W_B; unfold apart in *; lia]).
  clear C4_W.
  assert (C5_Ws : rw_cells psegs m5 (c_win cs) [CB (Z.to_nat (2 * c_ws c)) wsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_Ws | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ws A_B_Ws; unfold apart in *; lia]).
  clear C4_Ws.
  assert (C5_P : rw_cells psegs m5 (c_prv c) [CB (Z.to_nat (2 * c_ws c)) (over (2 * dc_prev_n cs (c_ws c)) psrc pj)])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_P | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_P A_P_B; unfold apart in *; lia]).
  clear C4_P.
  assert (C5_Ps : rw_cells psegs m5 (c_prv cs) [CB (Z.to_nat (2 * c_ws c)) psrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_Ps | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_Ps A_B_Ps; unfold apart in *; lia]).
  clear C4_Ps.
  assert (C5_H : rw_cells psegs m5 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_H | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_H A_H_B; unfold apart in *; lia]).
  clear C4_H.
  assert (C5_Hs : rw_cells psegs m5 (c_hd cs) [CB (Z.to_nat (2 * c_hs c)) hsrc])
    by (eapply rw_cells_transport_n ; [apply cb_size; lia | exact C4_Hs | exact MU5 | exact WM5
        | cbn [disjoint_from]; dsimp; clear - A_NS_Hs A_B_Hs; unfold apart in *; lia]).
  clear C4_Hs.
  (* ---- the whole write set, wmono ---- *)
  assert (MF1 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m m1)
    by (clear - MU1; eapply munch_weaken; [| exact MU1]; subfp2).
  assert (MF2 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m1 m2)
    by (clear - MU2; eapply munch_weaken; [| exact MU2]; subfp2).
  assert (MF3 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m2 m3)
    by (clear - MU3; eapply munch_weaken; [| exact MU3]; subfp2).
  assert (MF4 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m3 m4)
    by (clear - MU4; eapply munch_weaken; [| exact MU4]; subfp2).
  assert (MF5 : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m4 m5)
    by (clear - MU5; eapply munch_weaken; [| exact MU5]; subfp2).
  assert (MF : munch [(pd, pd + 112); (NS, NS + 5968); (c_win c, c_win c + 2 * c_ws c); (c_prv c, c_prv c + 2 * c_ws c);
            (c_hd c, c_hd c + 2 * c_hs c); (B, B + 4 * c_lb c)] m m5)
    by (eapply munch_trans; [| exact MF5]; eapply munch_trans; [| exact MF4]; eapply munch_trans; [| exact MF3];
        eapply munch_trans; [exact MF1 | exact MF2]).
  assert (WMF : wmono psegs m m5)
    by (eapply wmono_trans; [| exact WM5]; eapply wmono_trans; [| exact WM4]; eapply wmono_trans; [| exact WM3];
        eapply wmono_trans; [exact WM1 | exact WM2]).
  exact (K m5 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 MI5 C5_NS C5_pd C5_W C5_P C5_H C5_B C5_pv C5_S C5_Ws C5_Ps C5_Hs C5_Bs MF WMF).
Qed.

End A2.
