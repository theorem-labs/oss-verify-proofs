(** * MgU.GzI.IEndPMU — inflateEnd at the FULL relation on gzio's plain image (       , gzio H1d D3p; R0's [iend_spec] at raw
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      arguments, ahead of        's IReal move)

    [iend_rawPW] / [iend_rawP0]: inflateEnd(strm) as a [call_contract] over GzI/IInstRS's [zriSU], with a window
    ([W = addr pw], nonzero: zfree the window, then the state) or without ([W = 0]: zfree the state).
    - The machine part is GzI/GiEndWC's [gie_callW] / [gie_call0]. The relation supplies the cells they read
      ([end_readout]): the z_stream's state / zalloc / zfree / opaque words, the block's strm / mode words and its
      window pointer.
    - The rest of the stream (its public cells, and the private bytes inflateEnd does not write) is kept across the
      call: [call_contract_pick] lets the caller keep extra intervals and choose the inner contract per call (the
      mode word is the twin's).
    - The post is [iend_spec]'s: the public cells as they were, the private 64 bytes writable.

    [MgU/GzI/IEndPMU:        , H-ubsan U5 (a) (ii), 2026-11-04.  GzI/IEndP ported to minigzip's UBSan image MU
     by                      (psegs -> usegs, MU's pcs and addresses, the image bound 0x42000, pc-inflate's
     MU stream relation GzI/IInstRU / IInstRUi for IInstRS / IInstRSi); hand edits for UBSan's checks are
     marked (* MU: *).  NEW.] *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiEndWMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require GiEndWCMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK IInstRU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import IResetPMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** ** keeping extra intervals across a call, with the inner contract chosen per call *)
Section Pick.
Context {St ptr DS IS Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Lemma call_contract_pick : forall {A : Type} pc stk (O : list (ptr * Z)) (act : @M St A) X K K2 (O' : A -> list (ptr * Z))
    (pre' : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R' : A -> St -> mem -> word -> Prop),
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, pre' c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
     exists pre R, call_contract usegs env frame pc stk O act X (K ++ K2) O' pre R
       /\ pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7
       /\ forall r s' m' a0', keeps usegs K2 m m' -> R r s' m' a0' -> R' r s' m' a0') ->
  call_contract usegs env frame pc stk O act X K O' pre' R'.
Proof.
  intros A pc stk O act X K K2 O' pre' R' HP. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct (HP _ _ _ _ _ _ _ _ _ _ _ _ Hpre) as (pre & R & H & Hpre0 & HR). unfold call_contract in H.
  eapply implM_mono; [exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc m c s lo Henv Hpre0 Hlo Hsp Hfc)|].
  intros r s' ms' Hp. unfold gz_post in *.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & Hp).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  destruct Hp as (E & H1 & H2 & H3 & H4 & H5).
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact (GzCall.keeps_incl usegs _ _ m x17 H4 (incl_appl K2 (incl_refl K)))|].
  exact (HR r s' x17 x3 (GzCall.keeps_incl usegs _ _ m x17 H4 (incl_appr K (incl_refl K2))) H5).
Qed.

End Pick.

Section EndP.
Context {St ptr DS IS Cl : Type}.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable end_stack : Z.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis STK_END : 32 <= end_stack /\ 16 + cstack_of CFree <= end_stack.

Local Notation gie_callW := (GiEndWCMU.gie_callW gops cstack_of addr env frame end_stack FREE L_mi L_stk L_sep L_own
                               L_push L_pop L_trans L_mono L_above L_heap L_img L_lo L_sp STK_END).
Local Notation gie_call0 := (GiEndWCMU.gie_call0 gops cstack_of addr env frame end_stack FREE L_mi L_stk L_sep L_own
                               L_push L_pop L_trans L_mono L_above L_heap L_img L_lo L_sp STK_END).

(** *** the read-out: what inflateEnd reads, and the private bytes it leaves *)
Lemma end_readout : forall (m : mem) S z t As W,
  srepS_at usegs LF_U DF_U MgU.P.Z_drep.Z_ZCALLOC MgU.P.Z_drep.Z_ZCFREE placedU msgokU m S z t As W ->
  exists msgp jdt jrs,
  rw_cells usegs m (S + 48) [C8 (wz msgp)]
  /\ rw_cells usegs m (S + 56) (gie_zcells As (wz 0))
  /\ rw_cells usegs m (S + 88) [CB 8 jdt; C8 (wz (zs_adler z)); CB 8 jrs]
  /\ rw_cells usegs m As [C8 (wz S); C4 (wz (is_mode t))]
  /\ rw_cells usegs m (As + 88) [C8 (wz W)]
  /\ 16180 <= is_mode t <= 16211.
Proof.
  intros m S z t As W SA.
  unfold srepS_at, zsprivS, isk_wrS, ISLayout.isl_scalars, IS_SIZE_S in SA.
  destruct SA as (((msgp & jdt & jrs & MO & ZC) & ZR) & HH & HW & HM & SC & CL & CW & CC & CWn & RG & (WS & WW & WP)
                  & AP & IV).
  change ISLayout.isl_SIZE with 7176 in WS. pose proof WS as (WS0 & WS1 & _).
  exists msgp, jdt, jrs.
  destruct (rwc_uncons _ _ _ _ _ (S + 56) ZC ltac:(cbn; lia)) as (Cmsg & ZC56).
  destruct (proj1 (rwc_app usegs m (S + 56) [C8 (wz As); C8 (wz MgU.P.Z_drep.Z_ZCALLOC); C8 (wz MgU.P.Z_drep.Z_ZCFREE); C8 (wz 0)] _)
              ZC56) as (ZQ & ZR8).
  pose proof (MemRel.fields_nth usegs m As _ _ 0 0 8%nat _ SC eq_refl eq_refl) as F0.
  pose proof (MemRel.fields_nth usegs m As _ _ 1 8 4%nat _ SC eq_refl eq_refl) as F8.
  pose proof (MemRel.fields_nth usegs m As _ _ 14 88 8%nat _ SC eq_refl eq_refl) as F72.
  cbn [ISLayout.q_strm ISLayout.q_window] in F0, F72. rewrite Z.add_0_r in F0.
  split; [exact Cmsg|]. split; [exact ZQ|].
  split; [replace (S + 88) with (S + 56 + Z.of_nat (cells_size [C8 (wz As); C8 (wz MgU.P.Z_drep.Z_ZCALLOC);
                                                                 C8 (wz MgU.P.Z_drep.Z_ZCFREE); C8 (wz 0)])) by (cbn; lia);
          exact ZR8|].
  split; [apply (rwc_cons usegs m As _ _ (As + 8)); [exact (rw8 m As _ _ F0 WS ltac:(lia) ltac:(lia))
                                                    | exact (rw4 m As _ _ F8 WS ltac:(lia) ltac:(lia))| cbn; lia]|].
  split; [exact (rw8 m As _ _ F72 WS ltac:(lia) ltac:(lia))|].
  destruct RG as (MR & _). unfold HEAD, SYNC in MR. lia.
Qed.

(** *** the post's private 64 bytes *)
Lemma end_priv : forall (m m' : mem) S msgp jdt jrs ad opq,
  keeps usegs [(S, S + 56); (S + 88, S + 112)] m m' ->
  rw_cells usegs m (S + 48) [C8 (wz msgp)] -> rw_cells usegs m' (S + 56) (gie_zcells 0 opq) ->
  rw_cells usegs m (S + 88) [CB 8 jdt; C8 (wz ad); CB 8 jrs] ->
  exists j, rw_cells usegs m' (S + 48) [CB 64 j].
Proof.
  intros m m' S msgp jdt jrs ad opq KP Cm ZQ' ZR8.
  assert (Cm' : rw_cells usegs m' (S + 48) [C8 (wz msgp)]).
  { eapply GzCall.rw_cells_agree; [exact Cm| eapply GzCall.keeps_agree_iv; [exact KP| left; reflexivity| lia| cbn; lia]]. }
  assert (ZR8' : rw_cells usegs m' (S + 88) [CB 8 jdt; C8 (wz ad); CB 8 jrs]).
  { eapply GzCall.rw_cells_agree; [exact ZR8| eapply GzCall.keeps_agree_iv; [exact KP| right; left; reflexivity| lia| cbn; lia]]. }
  set (L := C8 (wz msgp) :: gie_zcells 0 opq ++ [CB 8 jdt; C8 (wz ad); CB 8 jrs]).
  assert (HL : rw_cells usegs m' (S + 48) L).
  { unfold L. apply (rwc_cons usegs m' (S + 48) _ _ (S + 56)); [exact Cm'| | cbn; lia].
    apply (proj2 (rwc_app usegs m' (S + 56) _ _)). split; [exact ZQ'|].
    replace (S + 56 + Z.of_nat (cells_size (gie_zcells 0 opq))) with (S + 88) by (cbn; lia). exact ZR8'. }
  exists (cells_bytes L). exact (rw_cells_merge usegs m' (S + 48) [] L [] HL).
Qed.

(** *** inflateEnd with a window *)
Lemma iend_rawPW : forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (z : zstrm) (s : inflate_state) (st pw : ptr)
    (p1 p2 : list byte) (Kx : list (Z * Z)),
  addr pw <> 0 ->
  disj_all ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr [(st, 7176); (pw, arr_len (is_window s))]) Kx ->
  owned_in addr O [(S, S + ZSTREAM_SIZE)] ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr [(st, 7176); (pw, arr_len (is_window s))]) ->
  0 < S -> Forall (fun iv => 0 < fst iv) (fp_of addr [(st, 7176); (pw, arr_len (is_window s))]) ->
  S mod 8 = 0 -> addr st mod 8 = 0 -> (* MU: UBSan's two alignment traps *)
  call_contract usegs env frame GZC_INFLATEEND end_stack (O ++ [(st, 7176); (pw, arr_len (is_window s))])
    (mbind (gfree gops (Some pw)) (fun _ => mbind (gfree gops (Some st)) (fun _ => mret Z_OK))) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) /\ zriSU m S z s (addr st) (addr pw) /\ a0 = wz S
       /\ kx_off addr (O ++ [(st, 7176); (pw, arr_len (is_window s))]) sp Kx)
    (fun rc _ m' a0' =>
       a0' = gzw rc /\ rw_cells usegs m' S (zs_head ni ai ti no ao to p1 p2)
       /\ (exists j, rw_cells usegs m' (S + ZSTREAM_PUB) [CB 64 j])).
Proof.
  intros O S ni ai ti no ao to z s st pw p1 p2 Kx PW0 DJ OWS SEP S0 POS S8 A8.
  unfold ZSTREAM_PUB, ZSTREAM_SIZE in *.
  cbn [fp_of map fst snd] in DJ, SEP, POS.
  apply Forall_cons_iff in SEP as [SEPs SEP]. apply Forall_cons_iff in SEP as [SEPw _].
  apply Forall_cons_iff in POS as [POSs POS]. apply Forall_cons_iff in POS as [POSw _]. cbn [fst snd] in *.
  apply (call_contract_pick env frame _ _ _ _ _ Kx [(S, S + 56); (S + 88, S + 112)]).
  intros c st0 m sp a0 a1 a2 a3 a4 a5 a6 a7 (ZH & ZR & -> & KO).
  unfold zriSU, srepS in ZR. destruct ZR as (_ & t & SQ & SA).
  pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & IW & _).
  destruct (IW PW0) as (WB & WL & _ & _).
  assert (WL0 : 0 <= arr_len (is_window s)) by (rewrite <- (SEQ_win_len s t SQ), WL; apply Z.pow_nonneg; lia).
  destruct (end_readout m S z t (addr st) (addr pw) SA) as (msgp & jdt & jrs & Cm & ZQ & ZR8 & GA & GW & RM).
  assert (DJ' : disj_all ((S + 56, S + 88) :: fp_of addr [(st, 7176); (pw, arr_len (is_window s))])
                         (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
  { unfold disj_all in *. apply Forall_app. split.
    - eapply Forall_impl; [| exact DJ]. intros [a b] D. cbn [fp_of map fst snd disjoint_from] in D |- *.
      destruct D as (D1 & D2 & D3 & _). repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia.
    - cbn [fp_of map fst snd]. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
        cbn [fst snd disjoint_from]; repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia. }
  assert (KO' : kx_off addr (O ++ [(st, 7176); (pw, arr_len (is_window s))]) sp (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
  { unfold kx_off, owned_in in *. apply Forall_app. split; [exact KO|].
    inversion OWS as [|? ? (lo & hi & Hin & L1 & H1) _]; subst. cbn [fst snd] in L1, H1.
    assert (Hin' : In (lo, hi) (fp_of addr (O ++ [(st, 7176); (pw, arr_len (is_window s))])))
      by (unfold fp_of; rewrite map_app; apply in_or_app; left; exact Hin).
    apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
      (left; apply Forall_cons; [| apply Forall_nil]; exists lo, hi; split; [exact Hin'| cbn [fst snd]; lia]). }
  eexists _, _. split.
  { exact (gie_callW O S (is_mode t) (arr_len (is_window s)) st pw (wz 0) (Kx ++ [(S, S + 56); (S + 88, S + 112)])
                     DJ' OWS ltac:(cbn [fp_of map fst snd]; constructor;
                     [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]) S0 POSs POSw WL0 RM S8 A8). }
  split; [split; [exact ZQ|]; split; [exact GA|]; split; [exact GW|]; split; [reflexivity| exact KO']|].
  intros rc s' m' a0' KP (-> & ZQ').
  split; [reflexivity|]. split.
  - eapply GzCall.rw_cells_agree; [exact ZH| eapply GzCall.keeps_agree_iv; [exact KP| left; reflexivity| lia| cbn; lia]].
  - exact (end_priv m m' S msgp jdt jrs _ _ KP Cm ZQ' ZR8).
Qed.

(** *** inflateEnd without a window *)
Lemma iend_rawP0 : forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (z : zstrm) (s : inflate_state) (st : ptr)
    (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr [(st, 7176)]) Kx ->
  owned_in addr O [(S, S + ZSTREAM_SIZE)] ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr [(st, 7176)]) ->
  0 < S -> Forall (fun iv => 0 < fst iv) (fp_of addr [(st, 7176)]) ->
  S mod 8 = 0 -> addr st mod 8 = 0 -> (* MU: UBSan's two alignment traps *)
  call_contract usegs env frame GZC_INFLATEEND end_stack (O ++ [(st, 7176)])
    (mbind (gfree gops (Some st)) (fun _ => mret Z_OK)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) /\ zriSU m S z s (addr st) 0 /\ a0 = wz S
       /\ kx_off addr (O ++ [(st, 7176)]) sp Kx)
    (fun rc _ m' a0' =>
       a0' = gzw rc /\ rw_cells usegs m' S (zs_head ni ai ti no ao to p1 p2)
       /\ (exists j, rw_cells usegs m' (S + ZSTREAM_PUB) [CB 64 j])).
Proof.
  intros O S ni ai ti no ao to z s st p1 p2 Kx DJ OWS SEP S0 POS S8 A8.
  unfold ZSTREAM_PUB, ZSTREAM_SIZE in *.
  cbn [fp_of map fst snd] in DJ, SEP, POS.
  apply Forall_cons_iff in SEP as [SEPs _]. apply Forall_cons_iff in POS as [POSs _]. cbn [fst snd] in *.
  apply (call_contract_pick env frame _ _ _ _ _ Kx [(S, S + 56); (S + 88, S + 112)]).
  intros c st0 m sp a0 a1 a2 a3 a4 a5 a6 a7 (ZH & ZR & -> & KO).
  unfold zriSU, srepS in ZR. destruct ZR as (_ & t & SQ & SA).
  destruct (end_readout m S z t (addr st) 0 SA) as (msgp & jdt & jrs & Cm & ZQ & ZR8 & GA & GW & RM).
  assert (DJ' : disj_all ((S + 56, S + 88) :: fp_of addr [(st, 7176)]) (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
  { unfold disj_all in *. apply Forall_app. split.
    - eapply Forall_impl; [| exact DJ]. intros [a b] D. cbn [fp_of map fst snd disjoint_from] in D |- *.
      destruct D as (D1 & D2 & _). repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia.
    - cbn [fp_of map fst snd]. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
        cbn [fst snd disjoint_from]; repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia. }
  assert (KO' : kx_off addr (O ++ [(st, 7176)]) sp (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
  { unfold kx_off, owned_in in *. apply Forall_app. split; [exact KO|].
    inversion OWS as [|? ? (lo & hi & Hin & L1 & H1) _]; subst. cbn [fst snd] in L1, H1.
    assert (Hin' : In (lo, hi) (fp_of addr (O ++ [(st, 7176)])))
      by (unfold fp_of; rewrite map_app; apply in_or_app; left; exact Hin).
    apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
      (left; apply Forall_cons; [| apply Forall_nil]; exists lo, hi; split; [exact Hin'| cbn [fst snd]; lia]). }
  eexists _, _. split.
  { exact (gie_call0 O S (is_mode t) st (wz 0) (Kx ++ [(S, S + 56); (S + 88, S + 112)])
                     DJ' OWS ltac:(cbn [fp_of map fst snd]; constructor;
                     [cbn [fst snd]; lia| constructor]) S0 POSs RM S8 A8). }
  split; [split; [exact ZQ|]; split; [exact GA|]; split; [exact GW|]; split; [reflexivity| exact KO']|].
  intros rc s' m' a0' KP (-> & ZQ').
  split; [reflexivity|]. split.
  - eapply GzCall.rw_cells_agree; [exact ZH| eapply GzCall.keeps_agree_iv; [exact KP| left; reflexivity| lia| cbn; lia]].
  - exact (end_priv m m' S msgp jdt jrs _ _ KP Cm ZQ' ZR8).
Qed.

End EndP.
