(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 1a8cad8cf3c7b801a10cda8f5694fc3c *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.F_memcpy Core.P.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Ltac unfold_ds_sizes_in X := unfold apart, blk_ok in X.

Lemma dlay_ranges : forall L, dlay_ok L ->
  (0 < dl_As L /\ dl_As L + 5968 < 2^62) /\ (0 < dl_Aw L /\ dl_Aw L + 65536 < 2^62) /\ (0 < dl_Ap L /\ dl_Ap L + 65536 < 2^62)
  /\ (0 < dl_Ah L /\ dl_Ah L + 65536 < 2^62) /\ (0 < dl_Ab L /\ dl_Ab L + 65536 < 2^62) /\ (0 < dl_S L /\ dl_S L + 112 < 2^63).
Proof.
  intros L H. destruct (lo_s L H) as (a1 & _ & a2 & _). destruct (lo_w L H) as (b1 & _ & b2 & _). destruct (lo_p L H) as (c1 & _ & c2 & _).
  destruct (lo_h L H) as (d1 & _ & d2 & _). destruct (lo_b L H) as (e1 & _ & e2 & _). destruct (lo_S L H) as (f1 & _ & f2).
  lia.
Qed.

Ltac lay_open LAY :=
  let R := fresh "LAYR" in
  pose proof (dlay_ranges _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f).

(* The stream's separation from the state blocks, posed folded ([apart] is opaque to [lia]); [zsep_S] reads them. *)
Ltac pose_lay_S_from HL :=
  let x1 := fresh "LSs" in let x2 := fresh "LSw" in let x3 := fresh "LSp" in let x4 := fresh "LSh" in let x5 := fresh "LSb" in
  pose proof (lo_Ss _ HL) as x1; pose proof (lo_Sw _ HL) as x2; pose proof (lo_Sp _ HL) as x3;
  pose proof (lo_Sh _ HL) as x4; pose proof (lo_Sb _ HL) as x5.


(* Separation of the stream (resp. the input) from the frame: the one place [dbel_S] / [dbel_NI] are unfolded. *)
Lemma dio_bel_NI : forall L nin nout lo hi, dio_sep L nin nout lo -> dbel_NI L lo hi -> dl_NI L + nin <= lo \/ hi <= dl_NI L.
Proof.
  intros L nin nout lo hi IO B. pose proof (io_nlo _ _ _ _ IO) as A. pose proof (io_ni _ _ _ _ IO) as P.
  unfold dsep_NI, dbel_NI in *. lia.
Qed.
Ltac zsep_S_with L B :=
  let Y := fresh "SEP" in
  lazymatch goal with
  | X : apart (dl_S L) _ B _ |- _ => pose proof X as Y
  | X : apart B _ (dl_S L) _ |- _ => pose proof X as Y
  end;
  unfold apart in Y; first [ clear - Y; lia | lia ].
Ltac zsep_S :=
  lazymatch goal with
  | |- context [dl_S ?L] =>
      first [ lazymatch goal with
              | |- context [dl_As L] => zsep_S_with L (dl_As L)
              | |- context [dl_Aw L] => zsep_S_with L (dl_Aw L)
              | |- context [dl_Ap L] => zsep_S_with L (dl_Ap L)
              | |- context [dl_Ah L] => zsep_S_with L (dl_Ah L)
              | |- context [dl_Ab L] => zsep_S_with L (dl_Ab L)
              end
            | let X := fresh "BSx" in
              first [ lazymatch goal with B : dbel_S L _ _ |- _ => pose proof B as X end
                    | lazymatch goal with B : dlay_below L _ _ |- _ => pose proof (dlay_below_S _ _ _ B) as X end ];
              unfold dbel_S in X; lia ]
  end.
Ltac zsep_NIf :=
  lazymatch goal with
  | |- context [dl_NI ?L] =>
      lazymatch goal with
      | IO : dio_sep L _ _ _ |- _ =>
          let X := fresh "BNIx" in
          first [ lazymatch goal with B : dbel_NI L _ _ |- _ => pose proof (dio_bel_NI _ _ _ _ _ IO B) as X end
                | lazymatch goal with B : dlay_below L _ _ |- _ => pose proof (dio_bel_NI _ _ _ _ _ IO (dlay_below_NI _ _ _ B)) as X end ];
          lia
      end
  end.
(* The input's disjointness from a kit footprint (frame, stream, state blocks, output), one fact per interval. *)
Ltac din_W_sep IO BEL :=
  let J0 := fresh "J" in pose proof (dio_below_NI _ _ _ _ _ IO BEL) as J0;
  let J1 := fresh "J" in pose proof (io_is _ _ _ _ IO) as J1; let J2 := fresh "J" in pose proof (io_iw _ _ _ _ IO) as J2;
  let J3 := fresh "J" in pose proof (io_ip _ _ _ _ IO) as J3; let J4 := fresh "J" in pose proof (io_ih _ _ _ _ IO) as J4;
  let J5 := fresh "J" in pose proof (io_ib _ _ _ _ IO) as J5; let J6 := fresh "J" in pose proof (io_io _ _ _ _ IO) as J6;
  let J7 := fresh "J" in pose proof (io_iS _ _ _ _ IO) as J7;
  unfold apart in J1, J2, J3, J4, J5, J6, J7; unfold zlength in J0, J1, J2, J3, J4, J5, J6, J7; repeat split;
  first [ clear - J0; lia | clear - J1; lia | clear - J2; lia | clear - J3; lia | clear - J4; lia | clear - J5; lia
        | clear - J6; lia | clear - J7; lia ].
(* The stream's image bound (dimg_S, folded) opened for the lia calls that need it: stores to the stream kept off
   the relro region and the image's tables. *)
Ltac img_open := repeat match goal with H : dimg_S _ |- _ => unfold dimg_S in H end.
Ltac below_close :=
  unfold dlay_below; repeat split;
  first [ lia
        | assumption
        | eapply dlay_below_img; eassumption
        | eapply dbel_S_mono; [first [eassumption | eapply dlay_below_S; eassumption] | lia]
        | eapply dbel_NI_mono; [first [eassumption | eapply dlay_below_NI; eassumption] | lia]
        | unfold dimg_S; lia ].

Ltac zsep_with LAY f :=
  let X := fresh "SEP" in pose proof (f _ LAY) as X || pose proof (f _ _ _ _ LAY) as X; unfold_ds_sizes_in X;
  first [ clear - X; lia | lia ].
Ltac zsep_io :=
  lazymatch goal with
  | IO : dio_sep ?L _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => zsep_with IO io_io
          | |- context [dl_S L] => zsep_with IO io_oS
          | |- context [dl_As L] => zsep_with IO io_os
          | |- context [dl_Aw L] => zsep_with IO io_ow
          | |- context [dl_Ap L] => zsep_with IO io_op
          | |- context [dl_Ah L] => zsep_with IO io_oh
          | |- context [dl_Ab L] => zsep_with IO io_ob
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_S L] => zsep_with IO io_iS
          | |- context [dl_As L] => zsep_with IO io_is
          | |- context [dl_Aw L] => zsep_with IO io_iw
          | |- context [dl_Ap L] => zsep_with IO io_ip
          | |- context [dl_Ah L] => zsep_with IO io_ih
          | |- context [dl_Ab L] => zsep_with IO io_ib
          end
      end
  end.
Ltac zsep_blk :=
  lazymatch goal with
  | LAY : dlay_ok ?L |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_with LAY lo_Ss
          | |- context [dl_Aw L] => zsep_with LAY lo_Sw
          | |- context [dl_Ap L] => zsep_with LAY lo_Sp
          | |- context [dl_Ah L] => zsep_with LAY lo_Sh
          | |- context [dl_Ab L] => zsep_with LAY lo_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => zsep_with LAY lo_sw
          | |- context [dl_Ap L] => zsep_with LAY lo_sp
          | |- context [dl_Ah L] => zsep_with LAY lo_sh
          | |- context [dl_Ab L] => zsep_with LAY lo_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => zsep_with LAY lo_wp
          | |- context [dl_Ah L] => zsep_with LAY lo_wh
          | |- context [dl_Ab L] => zsep_with LAY lo_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => zsep_with LAY lo_ph
          | |- context [dl_Ab L] => zsep_with LAY lo_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => zsep_with LAY lo_hb
          end
      end
  end.

Ltac zsep := first [ zsep_io | zsep_blk | zsep_S | zsep_NIf ].

Ltac k1_clr_all := repeat match goal with H : _ |- _ => clear H end.
Ltac k1_lia_small := solve [ k1_clr_all; lia ].
Ltac k1_bnd :=
  match goal with
  | B : (0 < ?X /\ _)%Z |- context [?X] => solve [ clear - B; lia ]
  | B : (0 <= ?X /\ _)%Z |- context [?X] => solve [ clear - B; lia ]
  | B : (0 < ?X)%Z |- context [?X] => solve [ clear - B; lia ]
  end.
Ltac k1_stk :=
  match goal with
  | S : stk _ _ ?lo _ |- _ =>
      solve [ repeat match goal with
              | H : ?T |- _ => lazymatch T with context [lo] => fail | _ => clear H end
              end; lia ]
  end.
Ltac k1_zsep_fast_with LAY f :=
  let X := fresh "SEP" in (pose proof (f _ LAY) as X || pose proof (f _ _ _ _ LAY) as X); unfold_ds_sizes_in X;
  clear - X; lia.
Ltac k1_zsep_io :=
  lazymatch goal with
  | IO : dio_sep ?L _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => k1_zsep_fast_with IO io_io
          | |- context [dl_S L] => k1_zsep_fast_with IO io_oS
          | |- context [dl_As L] => k1_zsep_fast_with IO io_os
          | |- context [dl_Aw L] => k1_zsep_fast_with IO io_ow
          | |- context [dl_Ap L] => k1_zsep_fast_with IO io_op
          | |- context [dl_Ah L] => k1_zsep_fast_with IO io_oh
          | |- context [dl_Ab L] => k1_zsep_fast_with IO io_ob
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_S L] => k1_zsep_fast_with IO io_iS
          | |- context [dl_As L] => k1_zsep_fast_with IO io_is
          | |- context [dl_Aw L] => k1_zsep_fast_with IO io_iw
          | |- context [dl_Ap L] => k1_zsep_fast_with IO io_ip
          | |- context [dl_Ah L] => k1_zsep_fast_with IO io_ih
          | |- context [dl_Ab L] => k1_zsep_fast_with IO io_ib
          end
      end
  end.
Ltac k1_zsep_blk :=
  lazymatch goal with
  | LAY : dlay_ok ?L |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => k1_zsep_fast_with LAY lo_Ss
          | |- context [dl_Aw L] => k1_zsep_fast_with LAY lo_Sw
          | |- context [dl_Ap L] => k1_zsep_fast_with LAY lo_Sp
          | |- context [dl_Ah L] => k1_zsep_fast_with LAY lo_Sh
          | |- context [dl_Ab L] => k1_zsep_fast_with LAY lo_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => k1_zsep_fast_with LAY lo_sw
          | |- context [dl_Ap L] => k1_zsep_fast_with LAY lo_sp
          | |- context [dl_Ah L] => k1_zsep_fast_with LAY lo_sh
          | |- context [dl_Ab L] => k1_zsep_fast_with LAY lo_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => k1_zsep_fast_with LAY lo_wp
          | |- context [dl_Ah L] => k1_zsep_fast_with LAY lo_wh
          | |- context [dl_Ab L] => k1_zsep_fast_with LAY lo_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => k1_zsep_fast_with LAY lo_ph
          | |- context [dl_Ab L] => k1_zsep_fast_with LAY lo_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => k1_zsep_fast_with LAY lo_hb
          end
      end
  end.

Ltac k1_zsep_fast := first [ k1_zsep_io | k1_zsep_blk ].
Ltac k1_side := first [ exact I | k1_zsep_fast | zsep_S | zsep_NIf | lia ].

Ltac k1_base a := lazymatch a with Z.add ?x _ => k1_base x | Z.sub ?x _ => k1_base x | _ => a end.
Ltac k1_pick_disj b :=
  lazymatch goal with
  | |- ((?lo <= _ /\ _ <= ?hi) \/ _)%Z =>
      first [ first [ let bl := k1_base lo in constr_eq bl b | let bh := k1_base hi in constr_eq bh b ]; left
            | right; k1_pick_disj b ]
  | |- (?lo <= _ /\ _ <= ?hi)%Z => first [ let bl := k1_base lo in constr_eq bl b | let bh := k1_base hi in constr_eq bh b ]
  end.
Ltac k1_inside :=
  solve [ simpl_sizes;
          lazymatch goal with |- context [(_ <= ?a /\ ?a + _ <= _)%Z] => let b := k1_base a in k1_pick_disj b end;
          lia ].

Ltac io_open IO :=
  let a := fresh "IOi" in let b := fresh "IOo" in
  pose proof (io_ni _ _ _ _ IO) as a; pose proof (io_no _ _ _ _ IO) as b.

Ltac slia_P_Z_dkit :=
  first [ exact I | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | k1_zsep_fast | zsep_S | zsep_NIf | lia | zsep ] ]
        | lia ].
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= slia_P_Z_dkit.

Ltac footprint_after_store segs m a bs ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write Wq mq m a bs) in MU; [ | lia | simpl_sizes; slia | cbn [inside]; first [ k1_inside | simpl_sizes; slia ] ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write segs m loq hiq a bs) in STq; [ | lia | simpl_sizes; slia ]
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Ltac open_zs H :=
  let p1 := fresh "zp1" in let p2 := fresh "zp2" in let p3 := fresh "zp3" in let r := fresh "zresv" in
  destruct H as (p1 & p2 & p3 & r & H); unfold zs_call_cells, zs_priv_cells in H; cbn [app] in H.
Ltac open_A H :=
  let h1 := fresh "hA1" in let h2 := fresh "hA2" in let h3 := fresh "hA3" in let h4 := fresh "hA4" in let h5 := fresh "hA5" in
  destruct H as (h1 & h2 & h3 & h4 & h5 & H); unfold dsA_cells in H.
Ltac open_B H :=
  let h1 := fresh "hB1" in let h2 := fresh "hB2" in let h3 := fresh "hB3" in
  destruct H as (h1 & h2 & h3 & H); unfold dsB_cells in H.
Ltac open_D H :=
  let h0 := fresh "hD0" in let h1 := fresh "hD1" in let h2 := fresh "hD2" in let h3 := fresh "hD3" in let h4 := fresh "hD4" in
  destruct H as (h0 & h1 & h2 & h3 & h4 & H); unfold dsD_cells in H.


Ltac open_DST ST :=
  let HA := fresh "GA" in let HB := fresh "GB" in let HC := fresh "GC" in let HD := fresh "GD" in
  let Hlt := fresh "Glt" in let Hdt := fresh "Gdt" in let Hbt := fresh "Gbt" in let Hblc := fresh "Gblc" in
  let Hheap := fresh "Gheap" in let Hdep := fresh "Gdep" in
  let Hwin := fresh "Gwin" in let Hprev := fresh "Gprev" in let Hhead := fresh "Ghead" in let Hpend := fresh "Gpend" in
  let Hlens := fresh "LENS" in let Hlay := fresh "LAY" in
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].

Ltac close_lens LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

Lemma cs_emit_out_len : forall c l, length (cs_out_rev (cs_emit c l)) = (length (cs_out_rev c) + length l)%nat.
Proof.
  intros c l. unfold cs_emit. destruct c as [ci cn ca o cao cti cto cm cd cad]. cbn [DeflateState.cs_out_rev cset_out_rev].
  rewrite rev_append_rev, length_app, length_rev. lia.
Qed.

Lemma arr_slice_length' : forall {X} (a : parr X) ofs n, length (arr_slice a ofs n) = Z.to_nat n.
Proof. intros. unfold arr_slice. apply arr_slice_nat_length. Qed.


Ltac cell_eq :=
  first [ reflexivity
        | f_equal; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ]
        | apply le4_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap32_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia
        | apply le2_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap16_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia ].

Ltac cells_sim_tac :=
  cbn [cells_sim cell_sim];
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | |- _ => solve [cell_eq]
  end.




Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_wz : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. rewrite (Z.mod_small v) by lia. apply Z.mod_small. lia.
Qed.

Lemma signed_wz : forall z, - 2^63 <= z < 2^63 -> bv_signed (wz z) = z.
Proof.
  intros z Hz. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (2 ^ 63) with 9223372036854775808 in Hz.
  change (18446744073709551616 / 2) with 9223372036854775808. Z.div_mod_to_equations. lia.
Qed.

Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 31) with 2147483648 in Hz. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma le8_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 8 z = le8 (wz z).
Proof. intros z Hz. unfold le8, word_to_le_bytes. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le4_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 4 z = le4 (wz z).
Proof. intros z Hz. unfold le4. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le2_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 2 z = le2 (wz z).
Proof. intros z Hz. unfold le2. rewrite unsigned_lit by lia. reflexivity. Qed.
Ltac fix_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => rewrite (le2_lit z) by lia
  end.

Ltac zs := zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

Lemma bv8_small : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof. intros v Hv. apply Z_to_bv_small. unfold bv_modulus. cbn. lia. Qed.




