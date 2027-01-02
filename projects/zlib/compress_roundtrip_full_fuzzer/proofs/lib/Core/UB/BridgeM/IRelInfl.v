(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of                    (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * Bridge.IRelInfl — INTERFACE (part C lead): the inflate state relation, S5 vs RT.

    S5 runs inflate on an [iw] = [inflate_state] (36 fields) + [icall] (the
    stream fields) + [iregs] (the C locals next/have/put/left/hold/bits/in/
    out/ret), with LOAD/RESTORE copying between them
    ([Z/InflateState.v:155,357,413,443]).  RT runs on an [InfSt] = [IState]
    (five sub-records [IHdr]/[IWin]/[ICur]/[ITab]/[IBld] plus hold/bits) +
    [Strm] + the bit reader [BR] + the output buffer [OB] + in/out/ret
    ([                           ,714]).  RT keeps one live copy of
    next/have/put/left in [BR]/[OB], so INSIDE the loop it relates to S5's
    registers, not to S5's [icall].

      [ist_core_rel]  the five [IState] clusters against [inflate_state]
      [is_rel]        between calls (hold/bits in the state)
      [iw_rel]        inside the loop (hold/bits, input and output in the
                      registers)

    Not related, on purpose: [msg] (the two models number the messages
    differently; the harness never reads msg), the allocation block ids,
    and [ic_next_in]/[ic_avail_in]/[ic_next_out]/[ic_avail_out] inside the
    loop (stale until RESTORE, as in the C).

    Ownership: the part C lead.  Groups import this file and do not edit it;
    an interface change goes through the lead (              ). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** [inftrees.h] ENOUGH (= ENOUGH_LENS + ENOUGH_DISTS = 852 + 592), the
    lens array (320) and the work array (288): S5's array lengths. *)
Definition ENOUGH : Z := 1444.
Definition NLENS : Z := 320.
Definition NWORK : Z := 288.

Definition codeptr_rel (c : ubsan_halts.ZlibSpec.zmodel.InflateState.codeptr) (r : UB.Spec.PngModel.Inflate.TblRef) :
  Prop :=
  match c, r with
  | ubsan_halts.ZlibSpec.zmodel.InflateState.CDyn o, UB.Spec.PngModel.Inflate.TRcodes o' => o = o'
  | ubsan_halts.ZlibSpec.zmodel.InflateState.CLenfix, UB.Spec.PngModel.Inflate.TRlenfix => True
  | ubsan_halts.ZlibSpec.zmodel.InflateState.CDistfix, UB.Spec.PngModel.Inflate.TRdistfix => True
  | _, _ => False
  end.

Definition hdr_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (h : UB.Spec.PngModel.Inflate.IHdr) :
  Prop :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s = UB.Spec.PngModel.Inflate.m_val (UB.Spec.PngModel.Inflate.h_mode
    h) /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_last s = UB.Spec.PngModel.Inflate.h_last h
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = UB.Spec.PngModel.Inflate.h_wrap h /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict s = UB.Spec.PngModel.Inflate.h_havedict h
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = UB.Spec.PngModel.Inflate.h_flags h /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_dmax s = UB.Spec.PngModel.Inflate.h_dmax h
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s = UB.Spec.PngModel.Inflate.h_check h /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s = UB.Spec.PngModel.Inflate.h_total h
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s = UB.Spec.PngModel.Inflate.h_head h.

(** The window: allocated on both sides or on neither; once allocated, S5's
    array has [2^wbits] slots and agrees with RT's on [[0, wsize)]. *)
Definition win_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (w : UB.Spec.PngModel.Inflate.IWin) :
  Prop :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits s = UB.Spec.PngModel.Inflate.w_wbits w /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize s = UB.Spec.PngModel.Inflate.w_wsize w
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave s = UB.Spec.PngModel.Inflate.w_whave w /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext s = UB.Spec.PngModel.Inflate.w_wnext w
  /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk s <> None <-> UB.Spec.PngModel.Inflate.w_alloc w = true)
  /\ (UB.Spec.PngModel.Inflate.w_alloc w = true ->
        arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s) = Z.shiftl 1 (UB.Spec.PngModel.Inflate.w_wbits w)
        /\ UB.Spec.PngModel.Inflate.w_wsize w <= arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s)
        /\ arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s) (UB.Spec.PngModel.Inflate.w_win w) 0
          (UB.Spec.PngModel.Inflate.w_wsize w)).

(** [back] is a signed int in S5 and unbounded in RT; it is a debugging
    counter the harness never observes, so only its 32-bit image is related. *)
Definition cur_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (u : UB.Spec.PngModel.Inflate.ICur) :
  Prop :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_length s = UB.Spec.PngModel.Inflate.u_length u /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset s = UB.Spec.PngModel.Inflate.u_offset u
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_extra s = UB.Spec.PngModel.Inflate.u_extra u /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_back s = swrap32 (UB.Spec.PngModel.Inflate.u_back u)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_was s = UB.Spec.PngModel.Inflate.u_was u.

Definition tab_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (t : UB.Spec.PngModel.Inflate.ITab) :
  Prop :=
  codeptr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s) (UB.Spec.PngModel.Inflate.t_lencode t)
  /\ codeptr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode s) (UB.Spec.PngModel.Inflate.t_distcode t)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s = UB.Spec.PngModel.Inflate.t_lenbits t /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s = UB.Spec.PngModel.Inflate.t_distbits t
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_next s = UB.Spec.PngModel.Inflate.t_next t
  /\ arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s) = ENOUGH
  /\ tbl_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s) (UB.Spec.PngModel.Inflate.t_codes t) 0 ENOUGH
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane s = UB.Spec.PngModel.Inflate.t_sane t.

(** The work array's contents are NOT related: RT never writes [b_work]
    ([inf_table] sorts into a fresh array), while S5 stores inflate_table's
    rewritten work back into [is_work]; inflate_table's result does not
    depend on work's incoming contents (S5's [ItProof.run1]).  pc-inflate,
                *)
Definition bld_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (b : UB.Spec.PngModel.Inflate.IBld) :
  Prop :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_ncode s = UB.Spec.PngModel.Inflate.b_ncode b /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen s = UB.Spec.PngModel.Inflate.b_nlen b
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist s = UB.Spec.PngModel.Inflate.b_ndist b /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_have s = UB.Spec.PngModel.Inflate.b_have b
  /\ arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens s) = NLENS /\ arr_rel
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens s) (UB.Spec.PngModel.Inflate.b_lens b) 0 NLENS
  /\ arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_work s) = NWORK.

Definition ist_core_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (st :
  UB.Spec.PngModel.Inflate.IState) : Prop :=
  hdr_rel s (UB.Spec.PngModel.Inflate.s_hdr st) /\ win_rel s (UB.Spec.PngModel.Inflate.s_win st) /\ cur_rel s
    (UB.Spec.PngModel.Inflate.s_cur st)
  /\ tab_rel s (UB.Spec.PngModel.Inflate.s_tab st) /\ bld_rel s (UB.Spec.PngModel.Inflate.s_bld st).

(** Between calls: hold and bits live in the state. *)
Definition is_rel (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (st : UB.Spec.PngModel.Inflate.IState) :
  Prop :=
  ist_core_rel s st /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold s = UB.Spec.PngModel.Inflate.s_hold st /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits s = UB.Spec.PngModel.Inflate.s_bits st.

(** The stream fields both models keep outside the loop locals. *)
Definition zstrm_rel (c : ubsan_halts.ZlibSpec.zmodel.InflateState.icall) (z : UB.Spec.PngModel.Inflate.Strm) : Prop :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_in c = UB.Spec.PngModel.Inflate.z_tin z mod 2 ^ 64 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c = UB.Spec.PngModel.Inflate.z_tout z
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ic_adler c = UB.Spec.PngModel.Inflate.z_adler z /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_data_type c = UB.Spec.PngModel.Inflate.z_dtype z.

(** Inside the loop: S5's registers against RT's [BR]/[OB]/locals.  The
    input array is the call's whole input ([ic_input], absolute indices
    from 0, as RT's [br_in]); the output array agrees up to [put]. *)
Definition iw_rel (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in
    let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
  let b := UB.Spec.PngModel.Inflate.q_br q in let o := UB.Spec.PngModel.Inflate.q_ob q in
  ist_core_rel s (UB.Spec.PngModel.Inflate.q_st q)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r = ZBitsIn.br_hold b /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r = ZBitsIn.br_bits b
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r = ZBitsIn.br_next b /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r = ZBitsIn.br_have b
  /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r
  /\ arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c) = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r
    + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r
  /\ arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c) (ZBitsIn.br_in b) 0 (arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c))
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r = UB.Spec.PngModel.Inflate.o_put o /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r = UB.Spec.PngModel.Inflate.o_left o
  /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r
  /\ arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf c) = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r
    + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r
  /\ arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf c) (UB.Spec.PngModel.Inflate.o_buf o) 0
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)
  /\ zstrm_rel c (UB.Spec.PngModel.Inflate.q_z q)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in r = UB.Spec.PngModel.Inflate.q_in q /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r = UB.Spec.PngModel.Inflate.q_out q /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret r = UB.Spec.PngModel.Inflate.q_ret q.

(* ------------------------------------------------------------------------- *)
(* Checkers                                                                  *)
(* ------------------------------------------------------------------------- *)

Definition codeptr_relb (c : ubsan_halts.ZlibSpec.zmodel.InflateState.codeptr) (r : UB.Spec.PngModel.Inflate.TblRef) :
  bool :=
  match c, r with
  | ubsan_halts.ZlibSpec.zmodel.InflateState.CDyn o, UB.Spec.PngModel.Inflate.TRcodes o' => o =? o'
  | ubsan_halts.ZlibSpec.zmodel.InflateState.CLenfix, UB.Spec.PngModel.Inflate.TRlenfix => true
  | ubsan_halts.ZlibSpec.zmodel.InflateState.CDistfix, UB.Spec.PngModel.Inflate.TRdistfix => true
  | _, _ => false
  end.

Lemma codeptr_relb_sound : forall c r, codeptr_relb c r = true -> codeptr_rel c r.
Proof. intros [o| |] [o'| |]; cbn; try discriminate; try tauto. apply Z.eqb_eq. Qed.

Definition hdr_relb (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (h : UB.Spec.PngModel.Inflate.IHdr) :
  bool :=
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s =? UB.Spec.PngModel.Inflate.m_val (UB.Spec.PngModel.Inflate.h_mode
    h)) && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_last s =? UB.Spec.PngModel.Inflate.h_last h)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s =? UB.Spec.PngModel.Inflate.h_wrap h) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict s =? UB.Spec.PngModel.Inflate.h_havedict h)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s =? UB.Spec.PngModel.Inflate.h_flags h) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_dmax s =? UB.Spec.PngModel.Inflate.h_dmax h)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s =? UB.Spec.PngModel.Inflate.h_check h) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s =? UB.Spec.PngModel.Inflate.h_total h)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s =? UB.Spec.PngModel.Inflate.h_head h).

Definition win_relb (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (w : UB.Spec.PngModel.Inflate.IWin) :
  bool :=
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits s =? UB.Spec.PngModel.Inflate.w_wbits w) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize s =? UB.Spec.PngModel.Inflate.w_wsize w)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave s =? UB.Spec.PngModel.Inflate.w_whave w) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext s =? UB.Spec.PngModel.Inflate.w_wnext w)
  && Bool.eqb (match ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk s with Some _ => true | None => false end)
    (UB.Spec.PngModel.Inflate.w_alloc w)
  && (negb (UB.Spec.PngModel.Inflate.w_alloc w)
      || ((arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s) =? Z.shiftl 1
        (UB.Spec.PngModel.Inflate.w_wbits w))
          && (UB.Spec.PngModel.Inflate.w_wsize w <=? arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s))
          && arr_relb (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window s) (UB.Spec.PngModel.Inflate.w_win w) 0
            (UB.Spec.PngModel.Inflate.w_wsize w))).

Definition cur_relb (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (u : UB.Spec.PngModel.Inflate.ICur) :
  bool :=
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length s =? UB.Spec.PngModel.Inflate.u_length u) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset s =? UB.Spec.PngModel.Inflate.u_offset u)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_extra s =? UB.Spec.PngModel.Inflate.u_extra u) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_back s =? swrap32 (UB.Spec.PngModel.Inflate.u_back u))
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_was s =? UB.Spec.PngModel.Inflate.u_was u).

Definition tab_relb (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (t : UB.Spec.PngModel.Inflate.ITab) :
  bool :=
  codeptr_relb (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s) (UB.Spec.PngModel.Inflate.t_lencode t)
  && codeptr_relb (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode s) (UB.Spec.PngModel.Inflate.t_distcode t)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s =? UB.Spec.PngModel.Inflate.t_lenbits t) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s =? UB.Spec.PngModel.Inflate.t_distbits t)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_next s =? UB.Spec.PngModel.Inflate.t_next t)
  && (arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s) =? ENOUGH)
  && tbl_relb (ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s) (UB.Spec.PngModel.Inflate.t_codes t) 0 ENOUGH
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane s =? UB.Spec.PngModel.Inflate.t_sane t).

Definition bld_relb (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (b : UB.Spec.PngModel.Inflate.IBld) :
  bool :=
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_ncode s =? UB.Spec.PngModel.Inflate.b_ncode b) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen s =? UB.Spec.PngModel.Inflate.b_nlen b)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist s =? UB.Spec.PngModel.Inflate.b_ndist b) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_have s =? UB.Spec.PngModel.Inflate.b_have b)
  && (arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens s) =? NLENS) && arr_relb
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens s) (UB.Spec.PngModel.Inflate.b_lens b) 0 NLENS
  && (arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.is_work s) =? NWORK).

Definition is_relb (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (st : UB.Spec.PngModel.Inflate.IState) :
  bool :=
  hdr_relb s (UB.Spec.PngModel.Inflate.s_hdr st) && win_relb s (UB.Spec.PngModel.Inflate.s_win st) && cur_relb s
    (UB.Spec.PngModel.Inflate.s_cur st)
  && tab_relb s (UB.Spec.PngModel.Inflate.s_tab st) && bld_relb s (UB.Spec.PngModel.Inflate.s_bld st)
  && (ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold s =? UB.Spec.PngModel.Inflate.s_hold st) &&
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits s =? UB.Spec.PngModel.Inflate.s_bits st).

Ltac irelb_split H :=
  repeat match type of H with
  | _ && _ = true => apply andb_prop in H; destruct H as [H ?H]
  end.

Ltac irelb_atoms :=
  repeat match goal with
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : arr_relb _ _ _ _ = true |- _ => apply arr_relb_sound in H
  | H : tbl_relb _ _ _ _ = true |- _ => apply tbl_relb_sound in H
  | H : codeptr_relb _ _ = true |- _ => apply codeptr_relb_sound in H
  end.

Lemma is_relb_sound : forall s st, is_relb s st = true -> is_rel s st.
Proof.
  intros s st H. unfold is_relb in H. irelb_split H.
  unfold is_rel, ist_core_rel. split; [|split; irelb_atoms; assumption].
  split; [|split; [|split; [|split]]].
  - unfold hdr_relb in H. irelb_split H. irelb_atoms. unfold hdr_rel. repeat split; assumption.
  - match goal with Hw : win_relb _ _ = true |- _ => unfold win_relb in Hw; irelb_split Hw end.
    irelb_atoms. unfold win_rel.
    match goal with Hb : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in Hb end.
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split.
    + destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk s); cbn in *; subst; split; congruence.
    + intros Ha. match goal with Ho : negb _ || _ = true |- _ => apply orb_prop in Ho; destruct Ho as [Hn|Hy] end.
      * rewrite Ha in Hn. discriminate.
      * irelb_split Hy. irelb_atoms. repeat split; assumption.
  - match goal with Hc : cur_relb _ _ = true |- _ => unfold cur_relb in Hc; irelb_split Hc end.
    irelb_atoms. unfold cur_rel. repeat split; assumption.
  - match goal with Ht : tab_relb _ _ = true |- _ => unfold tab_relb in Ht; irelb_split Ht end.
    irelb_atoms. unfold tab_rel. repeat split; assumption.
  - match goal with Hb : bld_relb _ _ = true |- _ => unfold bld_relb in Hb; irelb_split Hb end.
    irelb_atoms. unfold bld_rel. repeat split; assumption.
Qed.
