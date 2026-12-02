(*                      (                             , item TREP_WIN_GET_A / SET_A / TFP_A;                   ; api r2         
   ASAN+UBSAN, pin             82286177, lps         ):                         , the AU twin of the PLACED ASan text
   D17b/DUA/Tr2/ZtWinPfA.v (         ;                    copy, replay guard OK) by            's                    7 path
   rewrites (D17b.DUA[.Tr2] -> D17b.DUAU[.Tr2], AddrA -> AddrAU, DAImg -> DAUImg), 0 short-qualifier rewrites, one REVIEW
   line (REVIEW-VOCAB ArmStmtA: the proof reads ArmStmtA.ab3_addr only, the block-address projection AU ZtRepA itself
   uses). No literal; statements and proofs otherwise unchanged. The three laws of AU ZtWinA at the AU instance ZtRepA
   (trepA, tfpA): AU_A24's Section hypotheses TREP_WIN_GET_A / TREP_WIN_SET_A / TREP_WIN_TFP_A (I1 stubs in          's 4c).
   The ASan header follows. *)
(*                      (claim               ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/ZtWinPfA.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(*        (ASan arm 24's window, r0 PROOFS           ): DUA/ZtWinA r1's three window laws at the concrete ASan tables
   DUA/ZtRepA (trepA, tfpA): TREP_WIN_GET_A, TREP_WIN_SET_A, TREP_WIN_TFP_A. The port of unit-d's DU/ZtLawsPfU
   trep_win_get_ok / trep_win_set_ok / trep_win_tfp_ok, on mmap-port's ZtLawsPfA and pc-inflate's ZtRepLawsA helpers.
   - GET: trepA's win_repA holds sc_win's payload as [zbytesA (win_bytesA t)]; zbytes_winA restates it in the
     arr_slice form inflateBack_stmtA reads (rewrites only: never the 32768-element seq by conversion).
   - SET: the window's cells at m', every other piece of the tables (ihdr: an image global below A4; each header's and
     view's ranges: apart from the window's by ranges_apartA) kept by the frame; the window's block is unchanged.
   - TFP: the footprint reads sc_win_blkA LA, never the window's bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtWinA ZtLawsPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA ZtRepLawsA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** sc_win is the 4th arena block from the end *)
Lemma sc_win_blkA_app4 : forall (LA0 : list ablk3) b4 b3 b2 b1, sc_win_blkA (LA0 ++ [b4; b3; b2; b1]) = Some b4.
Proof.
  intros LA0 b4 b3 b2 b1. unfold sc_win_blkA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia. rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

(** the window's cells: ZtRepA's form and inflateBack's (DU/Sp/A24_aux.zbytes_win, at ZtRepA) *)
Lemma arr_slice_nat_mapA : forall {A} (a : parr A) n ofs,
  arr_slice_nat a ofs n = map (fun i => arr_get a (ofs + Z.of_nat i)) (seq 0 n).
Proof.
  intros A a n. induction n as [|n IH]; intros ofs; [reflexivity|].
  cbn [arr_slice_nat seq map]. rewrite Z.add_0_r. f_equal. rewrite IH, <- seq_shift, map_map.
  apply map_ext. intros i. f_equal. lia.
Qed.

Lemma zbytes_winA : forall t, zbytesA (win_bytesA t)
  = CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (DslZlib.zt_win t) 0 ZiBackStmtA.WIN_A)).
Proof.
  intros t. unfold zbytesA, win_bytesA, arr_slice, to_bytes. rewrite arr_slice_nat_mapA.
  replace (Z.to_nat ZiBackStmtA.WIN_A) with (N.to_nat DslZlib.SC_WIN) by reflexivity.
  rewrite length_map, length_seq. f_equal; try (rewrite map_map; apply map_ext; intros i; reflexivity).
Qed.

Section WinLaws.
  (* no run constants: ZtRepA reads psegs only *)

  Theorem trepA_win_get_ok : ZtWinA.TREP_WIN_GET_A trepA.
  Proof.
    intros m t LA HA LA0 p4 A4 b3 b2 b1 (IH & WR & _) ELA.
    destruct WR as (_ & b & Eb & _ & RW). rewrite ELA, sc_win_blkA_app4 in Eb. injection Eb as <-.
    rewrite zbytes_winA in RW. exact RW.
  Qed.

  Theorem trepA_win_tfp_ok : ZtWinA.TREP_WIN_TFP_A tfpA.
  Proof. intros t w LA HA a. reflexivity. Qed.

  Theorem trepA_win_set_ok : ZtWinA.TREP_WIN_SET_A trepA tfpA.
  Proof.
    intros m m' t LA HA LA0 p4 A4 b3 b2 b1 w (IH & WR & HR & ND & VP & RA & IB & VR & NDV) ELA IHI WL WG RW' KP.
    set (t' := DslZlib.zt_set_win t w).
    assert (EH : DslZlib.zt_heads t' = DslZlib.zt_heads t) by reflexivity.
    assert (Eb : sc_win_blkA LA = Some (p4, A4, 32784)) by (rewrite ELA; apply sc_win_blkA_app4).
    assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x -> ~ (A4 + 16 <= x < A4 + 16 + ZiBackStmtA.WIN_A) ->
                 m' (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx0 Ht Hn; exact (proj1 (KP x Hx0 (conj Ht Hn)))).
    (* the window's range is apart from every header's and view's range *)
    assert (WOUT : forall r x, In r (flat_map (view_rangesA HA t) (DslZlib.zt_ibufs t)
                                     ++ flat_map (head_rangesA HA) (DslZlib.zt_heads t)) ->
                     fst r <= x < fst r + snd r -> ~ (A4 + 16 <= x < A4 + 16 + ZiBackStmtA.WIN_A)).
    { intros r x Hr Hx Hw. unfold trep_rangesA in RA. rewrite Eb in RA.
      refine (ZtLawsPfA.apart_app_midA [] _ _ _ r x RA (or_introl eq_refl) Hr _ Hx).
      unfold ArmStmtA.ab3_addr. cbn [fst snd]. unfold ZiBackStmtA.WIN_A in Hw.
      change (Z.of_N DslZlib.SC_WIN) with 32768. lia. }
    split; [| split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]]].
    - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
      exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL| exact REL]].
      apply (ZtLawsPfA.ihdr_cellsA_keep m m' h e n c emax nmax cmax pad RW). intros x Hx0 HI.
      apply AG; [exact Hx0| left; exact HI|]. unfold LibRepA.ihdr_rangeA in HI. unfold ZiBackStmtA.WIN_A. lia.
    - destruct WR as (L4 & b' & Eb' & Sz & _). split; [exact L4|]. rewrite Eb in Eb'. injection Eb' as <-.
      exists (p4, A4, 32784). split; [exact Eb|]. split; [exact Sz|].
      rewrite zbytes_winA. exact RW'.
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
      apply (head_repA_frame m m' LA HA e HE). intros x Hx0 (r & Hr & Hx).
      apply AG; [exact Hx0| exact (tfpA_of_range t LA HA r x (head_rangeA_in t LA HA e r He Hr) Hx)|].
      apply (WOUT r x); [apply in_or_app; right; apply in_flat_map; exists e; auto| exact Hx].
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
      apply (ZtLawsPfA.view_repA_heads m' LA HA t t' e EH). apply (view_repA_frame m m' LA HA t e VE).
      intros x Hx0 (r & Hr & Hx).
      apply AG; [exact Hx0| exact (tfpA_of_range t LA HA r x (view_rangeA_in t LA HA e r He Hr) Hx)|].
      apply (WOUT r x); [apply in_or_app; left; apply in_flat_map; exists e; auto| exact Hx].
  Qed.
End WinLaws.
