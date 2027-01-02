(*         (ZIB_P,           ): the P twin of           's                (by           ; IbRomL6p's fixed tables). the code tables LEN reads, over        's IBMEM. Where a table lies (the state's
   codes array, or infback.c's fixed tables), its entries' range, and its address range; tab_ok's facts for one
   first-level or second-level lookup. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbRomL6p IbA_LenSym2p.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a table offset inside the codes array (as J6U/InflDec6.cofs_ok) *)
Definition ib_cofs (p : codeptr) : Prop := match p with CDyn ofs => 0 <= ofs <= 1444 | _ => True end.

Lemma lenfix_rng : forall i, 0 <= i < 512 -> 0 <= arr_get lenfix_a i < 2 ^ 32.
Proof.
  assert (K : forallb (fun i => (0 <=? arr_get lenfix_a i) && (arr_get lenfix_a i <? 2 ^ 32)) (zupto 512) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in K. intros i Hi. specialize (K i (proj2 (zupto_spec 512 i) Hi)).
  apply andb_prop in K as [K1 K2]. apply Z.leb_le in K1. apply Z.ltb_lt in K2. lia.
Qed.
Lemma distfix_rng : forall i, 0 <= i < 32 -> 0 <= arr_get distfix_a i < 2 ^ 32.
Proof.
  assert (K : forallb (fun i => (0 <=? arr_get distfix_a i) && (arr_get distfix_a i <? 2 ^ 32)) (zupto 32) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in K. intros i Hi. specialize (K i (proj2 (zupto_spec 32 i) Hi)).
  apply andb_prop in K as [K1 K2]. apply Z.leb_le in K1. apply Z.ltb_lt in K2. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Tab.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** a table in memory: its cells, its entries' range, its address range *)
  Lemma ib_tab_cells : forall (s : inflate_state) (M : word -> option byte) (p : codeptr),
    rod6p_clear M -> ibarrs v s M -> ib_cofs p ->
    cells DPImg.psegs M (ib_codeptr v p) 4 4 (cext p) (cat (is_codes s) p)
    /\ (forall i, 0 <= i < cext p -> 0 <= cat (is_codes s) p i < 2 ^ 32)
    /\ 0 < ib_codeptr v p /\ ib_codeptr v p + 4 * cext p < 2 ^ 63.
  Proof.
    intros s M p HR HA Hp. pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    destruct HA as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    pose proof ib_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct p as [o| |]; cbn [ib_codeptr cext cat ib_cofs] in *.
    - split; [|split; [intros i Hi; apply B3; lia | lia]].
      pose proof (cells_shift DPImg.psegs M (bc_S v + 1384) 4%nat 1444 (arr_get (is_codes s)) o Cc Hp) as X.
      intros i Hi. exact (X i Hi).
    - split; [exact (ib_lenfix_cells M HR)|]. split; [exact lenfix_rng|].
      unfold IB_LENFIX, ROD6P_LO, ROD6P_HI in *. lia.
    - split; [exact (ib_distfix_cells M HR)|]. split; [exact distfix_rng|].
      unfold IB_DISTFIX, ROD6P_LO, ROD6P_HI in *. lia.
  Qed.
End Tab.
End FXG.

(** ** tab_ok's facts for one lookup *)
(* the first level: the index is inside the table, the code's bits are at most root (at most 15); a link's second
   level (op <= 15 - root) is inside the table and its codes are not links, with bits at most 15 - root *)
Lemma tab1_facts : forall ty rd root ext h, tab_ok ty rd root ext = true -> 0 <= h ->
  let e := rd (BITSv h root) in
  0 <= BITSv h root < ext /\ 1 <= root <= 15 /\ 1 <= code_bits e <= root
  /\ ((code_op e = 0 \/ 16 <= code_op e) /\ term_ok ty root e = true
      \/ (1 <= code_op e <= 15 - root /\ code_bits e = root
          /\ (forall h', 0 <= h' -> 0 <= ls_idx2 e h' < ext
                                    /\ is_linkop (code_op (rd (ls_idx2 e h'))) = false
                                    /\ term_ok ty (15 - root) (rd (ls_idx2 e h')) = true))).
Proof.
  intros ty rd root ext h T Hh. cbv zeta.
  pose proof (BITSv_root h root) as Bi. destruct (tab_ok_root _ _ _ _ T) as (R1 & R2 & _).
  specialize (Bi ltac:(lia)).
  destruct (tab_root_entry ty rd root ext (BITSv h root) T Bi) as (B & _ & _ & [[NL TM] | (O1 & O2 & O3 & O4 & SUB)]).
  - split; [lia|]. split; [lia|]. split; [exact B|]. left. split; [|exact TM].
    apply is_linkop_false in NL. pose proof (InflateGarbBase.code_op_bound (rd (BITSv h root))). lia.
  - split; [lia|]. split; [lia|]. split; [exact B|]. right. split; [lia|]. split; [exact O2|].
    intros h' Hh'. unfold ls_idx2.
    pose proof (shiftr_BITSv_sub h' (code_bits (rd (BITSv h root))) (code_op (rd (BITSv h root)))
                  ltac:(lia) ltac:(lia)) as J.
    destruct (SUB _ J) as (S1 & S2).
    split; [pose proof (code_val_range (rd (BITSv h root))); lia|]. split; assumption.
Qed.
