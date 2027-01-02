(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (the UBSan bridge): the UBSan twin of unit-d's                md5                                 , at the UBSan image (my                   / UU_rt_zfree,            's malloc / free contracts, rt_zalloc         / rt_zfree        ) (                 ). NEW file. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* unit-d           , W5 M2-callees §1 (         ): the streams' allocator. run_init sets zalloc = rt_zalloc
   (       ) and zfree = rt_zfree (       ) (RtM2ZDefs zinit_cells), so the ZALLOC / ZFREE call sites of
   deflateInit2_, deflateEnd, inflateInit2_, inflate and inflateEnd reach the harness's two functions, not zlib's
   zcalloc / zcfree.

   The programs here are M1's (RtMSpec          l.55-58 and l.80-82), copied VERBATIM with primed names because
   RtMSpec does not build in this world (W5P over base-s6). In the world of record each primed name is RtMSpec's by
   reflexivity. A malloc's address is an [mpick] there; the call-site lemmas below pick the machine's address.

   - [rtz_alloc]: a call of rt_zalloc(opaque, items, size) implements [zalloc_s' (items * size)] in W5P's lx_env form:
               's two segments (ZL2W/UU_rt_zalloc, base-s6) around W5P's malloc contract. NULL is the Unr leaf (the
     machine aborts; M1 says munr), so the continuation sees only a block.
   - [rtz_free]: a call of rt_zfree(opaque, A) implements [g_free_s' (p, A)]:           's tail-call walk
     (ZL2W/UU_rt_zfree, copied by md5         ) and W5P's free contract. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_zalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_zfree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).

Definition RZ_ZALLOC : Z := (symaddr Symbols.Ubsan.s_rt_zalloc).
Definition RZ_ZFREE : Z := (symaddr Symbols.Ubsan.s_rt_zfree).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** ** M1's allocator effects, verbatim (RtMSpec gptr, g_malloc_s, g_free_s, zalloc_s) *)
Section Eff.
Local Open Scope mspec_scope.
Local Notation ret := Monad.mret.

Definition zgptr : Type := (Prog.bptr * Z)%type.

Definition g_malloc_s' (n : Z) : MP (option zgptr) :=
  r <- Prog.raw_malloc n ;;
  match r with None => ret None | Some b => bs <- Monad.mpick 1 ;; ret (Some (b, hd 0 bs)) end.
Definition g_free_s' (p : zgptr) : MP unit := Prog.raw_free (fst p).

Definition zalloc_s' (n : Z) : MP zgptr :=
  p <- g_malloc_s' (if n =? 0 then 1 else n) ;;
  match p with Some q => ret q | None => Monad.munr end.
End Eff.

(** the size rt_zalloc asks malloc for *)
Definition rtz_n (items size : Z) : Z := if items * size =? 0 then 1 else items * size.

Lemma implM_bind_k : forall {A B} (c : MP A) (f : A -> MP B) s Q ms,
  implM psegs c s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (mbind c f) s Q ms.
Proof. intros A B c f s Q ms H. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Section RTZ.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.

  Lemma rtz_alloc : forall {A : Type} (K : zgptr -> MP A) (POST : A -> St -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : St) (OW LB : list block) (items size lo B : Z) (errv canary : word),
    lx_env m s OW LB sp tp B lo errv canary -> lo <= bv_unsigned sp - 16 - RMALLOC_STACK ->
    a1 = wz items -> a2 = wz size -> 0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
    (forall (p : bptr) (Ab : Z) (junk : list byte) (s' : St) (m' : mem) (errv' : word)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       lx_env m' s' ((p, Ab, rtz_n items size) :: OW) LB sp tp B lo errv' canary ->
       rheap_pres (OW ++ LB) (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       rblock_range Ab (rtz_n items size) -> rw_cells psegs m' Ab [CB (Z.to_nat (rtz_n items size)) junk] ->
       implM psegs (K (p, Ab)) s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz Ab) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (mbind (zalloc_s' (items * size)) K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz RZ_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until canary. intros ENV LOSP -> -> RI RS RN KONT.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & B63 & ST & CEIL & GLO & ERRC & TP & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in GLO.
    assert (E16 : bv_unsigned (wz (bv_unsigned sp - 16)) = bv_unsigned sp - 16) by (apply unsigned_lit; lia).
    (* rt_zalloc's entry to malloc's entry *)
    eapply implM_evt.
    { exact (UU_rt_zalloc.rt_zalloc_s1_proof ra sp gp tp t0 t1 t2 s0 s1 a0 (wz items) (wz size) a3 a4 a5 a6 a7 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo ST ltac:(lia) MI). }
    intros ms1 (a1' & a2' & jk & m1 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
    assert (EN : UU_rt_zalloc.rt_zalloc_n (wz items) (wz size) = rtz_n items size).
    { unfold UU_rt_zalloc.rt_zalloc_n, rtz_n. rewrite !unsigned_lit by lia. rewrite !Z.mod_small by lia. reflexivity. }
    rewrite EN.
    (* the 16-byte frame is the stack's, below sp *)
    assert (ENV1 : lx_env m1 s OW LB (wz (bv_unsigned sp - 16)) tp B lo errv canary).
    { eapply (lx_env_munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m1); [exact HFRAME| exact ENV| exact MU1| exact WM1| exact MI1
        | rewrite E16; exact ST1| rewrite E16; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside fst snd]. split; [lia| exact I]. }
    assert (PR01 : rheap_pres (OW ++ LB) (bv_unsigned sp) m m1).
    { assert (LX : lx_pres (OW ++ LB) (bv_unsigned sp) [] m m1).
      { eapply lx_pres_of_munch; [exact MU1| exact WM1|].
        intros a (_ & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [outside fst snd]; (split; [|exact I]); try lia.
        pose proof (HBR _ _ _ bx HP Hb) as (_ & _ & _ & X1 & _). lia. }
      intros a Ha Hc. apply (LX a Ha). split; [cbn [rin_ivs]; tauto|].
      destruct Hc as [Hc|[Hc|Hc]]; [left; exact Hc| right; right; exact Hc| right; left; exact Hc]. }
    pose proof ENV1 as (HP1 & _ & _ & _ & _ & AUX1 & SPB1 & _ & ST1' & _ & _ & ERR1 & _ & MI1').
    rewrite E16 in SPB1, ST1'.
    (* malloc *)
    unfold zalloc_s', g_malloc_s'.
    apply implM_bind_k. apply implM_bind_k.
    eapply implM_bind.
    { eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 s (OW ++ LB) (rtz_n items size) lo B errv);
        [ exact HP1 | exact AUX1 | rewrite E16; exact SPB1 | rewrite E16; exact ST1' | exact CEIL
        | rewrite E16; unfold RMALLOC_STACK; lia | exact ERR1 | exact MI1' | exact TP | reflexivity
        | unfold rtz_n; destruct (Z.eqb_spec (items * size) 0); lia ]. }
    cbv beta. intros r s' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & PR).
    rewrite E16 in ST', HPR'.
    destruct r as [p|].
    2:{ cbv beta iota. apply implM_ret. apply evt_done. cbv beta iota. apply implM_unr. }
    destruct PR as (Ab & junk & -> & BR & HP' & CBk & _).
    pose proof BR as (BR0 & _ & BRN & BRC & _).
    (* M1's pick of the address: the machine's *)
    cbv beta iota.
    eapply implM_pick with (bs := [Ab]).
    change (fit 1 [Ab]) with [Ab]. cbn [hd].
    apply implM_ret. apply evt_done. cbv beta iota.
    apply implM_ret. apply evt_done. cbv beta.
    (* malloc's return to rt_zalloc's return *)
    replace (ret_pc (wz UU_rt_zalloc.rt_zalloc_ret1)) with (wz UU_rt_zalloc.rt_zalloc_ret1)
      by (symmetry; unfold UU_rt_zalloc.rt_zalloc_ret1; apply ret_pc_even; [lia| reflexivity]).
    assert (FR' : rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]).
    { eapply (rheap_pres_rw_cells (OW ++ LB) (bv_unsigned sp - 16) m1 m'); [exact HPR'| exact FR1|].
      unfold rclient_range. left. lia. }
    assert (EA : bv_unsigned (wz Ab) = Ab) by (apply unsigned_lit; lia).
    eapply implM_evt.
    { eapply (UU_rt_zalloc.rt_zalloc_s2_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra jk F fc m' lo);
        [ rewrite E16; exact ST' | rewrite E16; lia | rewrite E16; exact FR' | rewrite EA; lia | exact MI' ]. }
    intros ms2 (-> & ST2). rewrite E16 in ST2 |- *.
    replace (bv_unsigned sp - 16 + 16) with (bv_unsigned sp) in * by lia.
    rewrite Z_to_bv_bv_unsigned.
    assert (HPRs : rheap_pres (OW ++ LB) (bv_unsigned sp) m m').
    { eapply rheap_pres_trans; [exact PR01|]. eapply rheap_pres_weaken; [exact HPR'| lia| intros bx Hb; exact Hb]. }
    eapply (KONT p Ab junk s' m' errv' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6); [| exact HPRs| exact EFA'| exact ESO'| exact BR| exact CBk].
    eapply (lx_env_heap m m' s s'); [exact ENV| | exact HP'| exact MI'| exact ST2| exact ERR'| exact AUX'].
    eapply rheap_pres_weaken; [exact HPRs| lia| intros bx Hb; apply in_or_app; right; exact Hb].
  Qed.

  Lemma rtz_free : forall {A : Type} (K : unit -> MP A) (POST : A -> St -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : St) (OW LB : list block) (p : bptr) (Ab n lo B : Z) (errv canary : word),
    lx_env m s ((p, Ab, n) :: OW) LB sp tp B lo errv canary -> lo <= bv_unsigned sp - RFREE_STACK ->
    a1 = wz Ab ->
    (forall (s' : St) (m' : mem) (errv' : word) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       lx_env m' s' OW LB sp tp B lo errv' canary ->
       rheap_pres (OW ++ LB) (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       implM psegs (K tt) s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (mbind (g_free_s' (p, Ab)) K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz RZ_ZFREE) fc None m (seg_rom psegs)).
  Proof.
    intros until canary. intros ENV LOSP -> KONT.
    pose proof ENV as (HP & _ & _ & _ & _ & AUX & SPB & B63 & ST & CEIL & GLO & ERRC & TP & MI).
    cbn [app] in HP.
    (* rt_zfree's two instructions: a tail call of free with a0 = a1 *)
    eapply implM_evt.
    { exact (UU_rt_zfree.rt_zfree_proof ra sp gp tp t0 t1 t2 s0 s1 a0 (wz Ab) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m). }
    intros ms1 ->.
    unfold g_free_s'. cbn [fst].
    eapply implM_bind.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s ((p, Ab, n) :: OW ++ LB) p Ab n lo B errv);
        [ exact HP | left; reflexivity | exact AUX | exact SPB | exact ST | exact CEIL | exact LOSP | exact ERRC | exact MI
        | exact TP | reflexivity ]. }
    cbv beta. intros [] s' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & HP').
    rewrite (lb_remove_head p Ab n (OW ++ LB) (HND _ _ _ HP)) in HPR', HP'.
    eapply (KONT s' m' errv u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6); [| exact HPR'| exact EFA'| exact ESO'].
    eapply (lx_env_heap m m' s s' ((p, Ab, n) :: OW) OW LB); [exact ENV| | exact HP'| exact MI'| exact ST'| exact ERR'| exact AUX'].
    eapply rheap_pres_weaken; [exact HPR'| lia| intros bx Hb; apply in_or_app; right; exact Hb].
  Qed.
End RTZ.
End WithCeiling0.
