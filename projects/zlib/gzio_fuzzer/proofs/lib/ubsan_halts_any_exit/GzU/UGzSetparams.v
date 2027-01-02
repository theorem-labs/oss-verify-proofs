(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzSetparams — on the UBSan image ([usegs]), ported from GzC2W.PGzSetparams — gzsetparams' contract on gzio_fuzzer's image (c2, wrappers)

    gzsetparams (UBSan 0x1e894) pushes its 32-byte frame (ra, s0..s2) first, on every path.  NULL, a non-writing
    handle (mode or err) and a direct one return Z_STREAM_ERROR, and unchanged parameters Z_OK, through the
    epilogue at 0x1e9a0 ([sp_exit]); after the NULL test, UBSan's alignment check on the handle traps unless it is
    8-aligned ([UTrap.handle_align]).  Then: the pending seek's gz_zero (its error returns the handle's err); with
    buffers, gz_comp(state, Z_BLOCK) when input is pending (its error returns the handle's err), then
    deflateParams(strm, level, strategy), whose result is ignored; then level and strategy are stored and Z_OK
    returned.

    The theorem is [GzContracts.gzsetparams_stmt] itself ([gzsetparams_ok]).  The callees: gz_zero and gz_comp by
    [GzContracts.gz_zero_stmt] / [gz_comp_stmt] (what the instance proves: projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzOblW.v), deflateParams by
    [GzDeflCalls.dparams_spec]; the write fd's [wr_ok] reaches gz_comp's state by [GzEnvLaws.law_wr_frame];
    deflateParams' stream flag comes back to the handle's by [GzContracts.zrd_weak_law].  Only GzContracts'
    definitions are used. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzKeep GzComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WErr14 PGzFlush PGzCloseW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzPrintf UGzComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UGzSetparams () := KReplay.lz_vm "##JmI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz;GzContracts6in_int!t?,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!uX?2!sD=8positive!sKI3!sKG1!uY>!v892eq00C45stdpp9bitvector;definitions;bv_unsigned!uc>N02!x=o3gzw!uD<4landC!uF76eq_indI!uH@2bv!ukC7Z_to_bv!uI`3GzP6GzLeaf6gzw_wz!uH<6modulo!t=aLib6MStateA!ww'_lit_wra!{&=4ones!sD<9land_!sI@>pow_pos_nonneg!{v@1!zC84True!}V>:pow!t+&C4!sJ&9micromega9SatDivModCZ_mod!sP&!t]4!{\2!tY39Datatypes:comparison!tc>7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!xY$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!}7$!u@;uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#6a-!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!{Q=div_mod!yYF7!wTE7!wTI!#3185Fals!#32>3ad!u?=3mul!sC=div!#3eBdiv!#3e0!st<=mod_pos_bound!uiI5!#3RA2K!x[@!#3R/3!tAD5Psatz06!sOK2!tl<3nat!sEC1!t5K4!yX>3Pol01!#9X?3!vBN2!tbK5!sOK7!tLN!v07!#7V+3!sD@2!}AF8!}AE!wz=6option!t7H5!t7E3!sIE!slF6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma sp_in_advance0 : forall {ptr DS IS : Type} (g : gzst ptr DS IS), in_advance 0 g = g.
Proof.
  intros ptr DS IS g.
  destruct g as [self x mode fd path size want inb outb direct junk how again start eof past level strategy reset skip
                 seek err msg [src ain nout aout z]].
  unfold in_advance, set_ain, set_src, set_strm. cbn. destruct src; rewrite ?Z.add_0_r, Z.sub_0_r; reflexivity.
Qed.

(** The API invariant survives storing level and strategy. *)
Lemma sp_api_setls : forall {ptr DS IS : Type} (g : gzst ptr DS IS) lv st,
  api_ok (Some g) -> api_ok (Some (set_strategy st (set_level lv g))).
Proof. intros ptr DS IS g lv st H g' E. injection E as <-. exact (H g eq_refl). Qed.

Lemma sp_ok_setls : forall {ptr DS IS : Type} (g : gzst ptr DS IS) lv st,
  gz_ok g -> in_int lv -> in_int st -> gz_ok (set_strategy st (set_level lv g)).
Proof. intros ptr DS IS g lv st H Hl Hs. unfold gz_ok in *. destruct g; cbn in *. intuition. Qed.

Section SP.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzrd_weak : zrd_weak_law zrd.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.

(** [GzContracts.gzsetparams_stmt], unfolded. *)
Definition gzsetparams_s : Prop :=
  forall (f : option G) (file level strategy : Z),
  in_int level -> in_int strategy -> gz_room f 0 -> api_ok f ->
  gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame FGzsetparams f (gzsetparams gops gfuel f level strategy)
    [] fst
    (fun c s m _ a0 a1 a2 _ _ _ _ _ =>
       at_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 /\ a1 = gzw level
       /\ a2 = gzw strategy /\ wr_okf wr_ok s f)
    (res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f 0 file).

Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hzero : gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
Hypothesis Hcomp : gz_comp_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
Hypothesis DPARAMS : dparams_spec usegs gops gzio_callee_pc_u cstack_of addr zrd d_tin d_tout dblocks env frame.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hcstk_nn : forall f, 0 <= cstack_of f.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stack_of FGzsetparams.
Hypothesis Hstk_zero : 32 + stack_of FGz_zero <= stack_of FGzsetparams.
Hypothesis Hstk_comp : 32 + stack_of FGz_comp <= stack_of FGzsetparams.
Hypothesis Hstk_dp : 32 + cstack_of CDeflateParams <= stack_of FGzsetparams.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Local Ltac sp_kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).
Local Ltac cbr K := brf K; sp_kclean K; try (exfalso; lia).

Ltac sp_laws :=
  let L := fresh "L" in
  pose proof Hlaws as L;
  destruct L as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma sp_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma sp_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** gzsetparams' post, for the entry's registers and world. *)
Definition sp_Q (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) : option G * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => own (fst r))
    (res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g0) 0 file).

(** Inside the 32-byte frame (ra, s0, s1, s2 saved) at [pc]: [Rr] what the code point needs of s0, s1, s2, a1, a2,
    a3; s3..s11 as at entry; the handle [g'] at [file] with [PGzFlush.w_ok] of the entry's [g0]; the world framed
    from the entry's. *)
Definition sp_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St)
    (ms' : machine_state) : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
         (m' : mem),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  r18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom usegs)
    /\ Rr r8 r9 r18 a1 a2 a3 /\ frm0 fc'
    /\ env c s' m' (own (Some g')) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells usegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ w_ok g0 g'.

(** The live code points: s0 / a1 the handle, s1 / a3 the level, s2 / a2 the strategy. *)
Definition sp_R (file level strategy : Z) : word -> word -> word -> word -> word -> word -> Prop :=
  fun r8 r9 r18 a1 a2 a3 => r8 = wz file /\ r9 = gzw level /\ r18 = gzw strategy
                            /\ a1 = wz file /\ a2 = gzw strategy /\ a3 = gzw level.

(** At 0x1f0d0 (deflateParams' entry): s0 / a1 the handle, s1 the level, s2 the strategy (a2 / a3 may hold
    gz_comp's leftovers). *)
Definition sp_R1 (file level strategy : Z) : word -> word -> word -> word -> word -> word -> Prop :=
  fun r8 r9 r18 a1 _ _ => r8 = wz file /\ r9 = gzw level /\ r18 = gzw strategy /\ a1 = wz file.

(** At 0x1f110 (a1 the handle): return its err. *)
Lemma sp_fin_err : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z)) g0 g' s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo ->
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f210
        (fun _ _ _ a1 _ _ => a1 = Z_to_bv 64 file) g' s' ms' ->
  evt usegs (sp_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (Some g', g_err g') s') ms'.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros until ms'. intros Henv Hlo Hlo0 H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & -> & Ha1 & Hfc & Henv' & Hfr & FR & Hf & Hw).
  subst a1. sp_laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  apply head_again_c4 in Hhead.
  (* lw a0,120(a1); ld ra / s0 / s1 / s2; add sp,sp,32; ret *)
  zstep. rewrite sx32_wz by lia.
  do 6 zstep.
  apply evt_done. unfold sp_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split.
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr|]. split; [apply keeps_nil|].
  destruct Hw as (Hapi & Emd & Hmd & Efd & Hused & Hxp).
  split; [split; [rewrite gzw_wz; reflexivity | exact Hf]|].
  split; [cbn [snd]; unfold in_int in *; lia|].
  split; [|exact Hapi].
  split; [intros E; discriminate|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Emd|]. split; [exact Efd|]. split; lia.
Qed.

(** Back from a callee called at the frame's sp. *)
Lemma sp_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) (ra s0 s1 s2 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -32)) [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  frame c s s'' m0 m' sp [] /\ rw_cells usegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra].
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros until s2. intros Hfr Hfr' FR Esp. sp_laws.
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I].
Qed.

(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed from
    the entry, the saved registers unchanged. *)
Lemma sp_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W (ra s0 s1 s2 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra].
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros until s2. intros Henv Hfr FR Esp MU Hsub WM MI. sp_laws.
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I].
Qed.

(** At 0x1f0ec (a1 the handle, a3 / a2 level / strategy): store them, return Z_OK. *)
Lemma sp_fin_ok : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z)) g0 g' s' ms'
    level strategy,
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo -> in_int level -> in_int strategy ->
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1ec
        (fun _ _ _ a1 a2 a3 => a1 = Z_to_bv 64 file /\ a2 = gzw strategy /\ a3 = gzw level) g' s' ms' ->
  evt usegs (sp_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0
               (Some (set_strategy strategy (set_level level g')), Z_OK) s') ms'.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros until strategy. intros Henv Hlo Hlo0 Hlv Hst H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & -> & (Ha1 & Ha2 & Ha3) & Hfc & Henv' & Hfr & FR & Hf & Hw).
  subst a1 a2 a3. rewrite !gzw_wz. sp_laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (keep_intro _ Hzs) as KZs. pose proof (keep_intro _ Hfields) as KF. pose proof (keep_intro _ Hmem) as KM.
  pose proof (keep_intro _ Hz) as KZ. pose proof (keep_intro _ FR) as KFR. pose proof (keep_intro _ Henv') as KEnv.
  pose proof (keep_intro _ Hfr) as KFr. pose proof (keep_intro _ Hf) as Kf.
  clear Hzs Hfields Hmem Hz FR Henv' Hfr Hf.
  pose proof (munch_refl (head_iv addr g') m') as MUh. pose proof (wmono_refl usegs m') as WMh.
  unfold head_iv in MUh. rewrite <- Hfile in MUh. unfold GZ_OFF_STRM in MUh.
  unfold gz_head in Hhead.
  (* li a0,0; sw a3,96(a1); sw a2,100(a1) *)
  zstep. zstep. zstep.
  unfold keep in KZs, KF, KM, KZ, KFR, KEnv, KFr, Kf.
  set (g3 := set_strategy strategy (set_level level g')).
  lazymatch goal with Hh : rw_cells _ ?mm file (C4 (Z_to_bv 64 (x_have (g_x g'))) :: _) |- _ =>
    assert (Hrel3 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g')) g3);
    [ eapply (gz_rel_head usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                _ mm g' g3 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2);
      [ rewrite <- Hfile; exact KZs | exact KF | exact KM | rewrite <- Hfile; exact KZ
      | exact Hdisj | exact Hrng | unfold head_iv; rewrite <- Hfile; exact MUh | exact WMh
      | rewrite <- Hfile; unfold gz_head; exact Hh
      | exact KF
      | .. ]; reflexivity
    | ];
    destruct (sp_own_step c s s' m _ mm (own (Some g')) sp tp lo [(file, file + 136)] ra s0 s1 s2 KEnv KFr KFR Esp MUh)
      as (Henv2 & Hfr2 & FR2);
    [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
      rewrite <- Hfile in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
    | exact WMh | assumption | ]
  end.
  (* ld ra / s0 / s1 / s2; add sp,sp,32; ret *)
  do 6 zstep.
  apply evt_done. unfold sp_Q, gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split.
  { eapply (Lpop c s' _ _ sp _ tp lo s m _ Henv2 Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR2) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr2|]. split; [apply keeps_nil|].
  destruct Hw as (Hapi & Emd & Hmd & Efd & Hused & Hxp).
  split.
  { split; [rewrite gzw_wz; reflexivity|]. cbn [fst].
    split; [split; [exact Hfile | rewrite Hfile; exact Hrel3]|].
    intros g4 E. injection E as <-. split; [apply sp_ok_setls; assumption | split; [exact Hnz | exact Hhi]]. }
  split; [cbn [snd]; unfold Z_OK; lia|].
  split; [|exact (sp_api_setls g' level strategy Hapi)].
  split; [intros E; discriminate|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Emd|]. split; [exact Efd|]. unfold gz_used in *; cbn in *. split; lia.
Qed.

(** After the buffers part: at 0x1f110 after gz_comp's error, else at 0x1f0ec. *)
Definition sp_K (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (level strategy : Z) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f210
                        (fun _ _ _ a1 _ _ => a1 = Z_to_bv 64 file) (fst r) s' ms'
  else sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1ec
         (fun _ _ _ a1 a2 a3 => a1 = Z_to_bv 64 file /\ a2 = gzw strategy /\ a3 = gzw level) (fst r) s' ms'.

Lemma sp_ret_inv : forall {A} (a : A) (s : St) (Q : A -> St -> machine_state -> Prop) ms,
  implM usegs (mret a) s Q ms -> evt usegs (Q a s) ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err. intros A a s Q ms H. exact H. Qed.

(** At 0x1f0d0 (no input pending): deflateParams(strm, level, strategy), then on to 0x1f0ec. *)
Lemma sp_dp : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (g0 ga : G) (st : St)
    (ms : machine_state) level strategy (d : DS),
  in_int level -> in_int strategy -> lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 ->
  0 <= lo -> g_size ga <> 0 -> g_direct ga = 0 -> s_ain (g_strm ga) = 0 -> s_z (g_strm ga) = ZDef d ->
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1d0 (sp_R1 file level strategy) ga st ms ->
  evt usegs (sp_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 level strategy
               (let '(d', outb, _) := gd_params gops d (s_aout (g_strm ga)) level strategy in
                (out_put outb (set_z (ZDef d') ga), 0)) st) ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 ga st ms level strategy d
         Hlv Hst Hlo Hsp Hlo0 Hsz Hd0 Hain Ez H. sp_laws.
  pose proof (Hcstk_nn CDeflateParams) as Hcdp. pose proof (Hstk_nn FGz_zero) as Hsn_z.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Ha1) & Hfc & Henv' & Hfr & FR & Hf & Hw).
  subst r8 r9 r18 a1.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok ga eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof Hw as (Hapi & Emd & Hmw & Efd & Hused & Hxp).
  destruct (Hapi ga eq_refl) as (Hsrc & Hwa & _).
  assert (Hmwa : g_mode ga = GZ_WRITE) by (rewrite Emd; exact Hmw).
  destruct (Hwa Hmwa) as (Hfresh & Hroom & Hsi & Hmsg & Hout & Hflat & Hsw).
  assert (Hcl : comp_live ga) by (split; [exact Hsz| split; [exact Hmwa | exact Hd0]]).
  destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                      & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (Hfi & Hfo & _ & _ & _ & _ & _ & Hfcl & _).
  destruct (Hfi Hsz) as (pi & Epi & Einp).
  assert (Hol : out_live ga) by (split; [exact Hsz | right; exact Hd0]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  destruct (Hfcl Hcl) as (Eno & Eao).
  pose proof Hz as Hz0. unfold gz_zstate in Hz0. rewrite Ez in Hz0. destruct Hz0 as (ZR & Eti & Eto).
  assert (Hlen : zlen (b_data (g_out ga)) = g_size ga).
  { rewrite (Houtlen Hol). rewrite Hmwa. cbn. lia. }
  set (w := lsub (b_data (g_out ga)) (s_nout (g_strm ga)) (s_aout (g_strm ga))).
  assert (Hwl : zlen w = s_aout (g_strm ga)).
  { unfold w, lsub, zlen. rewrite length_firstn, length_skipn. unfold zlen in Hlen. lia. }
  assert (Eno' : no = addr po + s_nout (g_strm ga)) by (rewrite Eno, Eoutp; reflexivity).
  assert (Enw : no + zlen w = addr po + g_size ga) by (rewrite Eno', Hwl; lia).
  (* the call's premises *)
  pose proof (zkeep_disj addr dblocks iblocks ga pi po d (s_nout (g_strm ga)) (g_size ga) Hsz Epi Epo Ez Hdisj
                ltac:(lia) ltac:(lia) ltac:(lia)) as HKx. cbv zeta in HKx.
  pose proof (owned_in_live addr dblocks iblocks ga pi po d (s_nout (g_strm ga)) (g_size ga) Hsz Epi Epo Ez
                ltac:(lia) ltac:(lia) ltac:(lia)) as HOw.
  pose proof (win_apart addr dblocks iblocks ga pi po d (s_nout (g_strm ga)) (s_aout (g_strm ga)) Hsz Epi Epo Ez Hdisj
                ltac:(lia) ltac:(lia) ltac:(lia)) as HWin.
  pose proof (zkeep_owned addr dblocks iblocks ga pi po (s_nout (g_strm ga)) Hsz Epi Epo ltac:(lia)) as HKo.
  rewrite <- Hfile in HKx, HOw, HWin.
  rewrite <- Enw, <- Eno' in HKx, HOw. rewrite <- Hwl, <- Eno' in HWin.
  rewrite <- Einp, <- Eoutp in HKx, HKo.
  pose proof (DPARAMS (own (Some ga)) (file + GZ_OFF_STRM) ni no level strategy d (gz_live ga) w p1 p2
                (zkeep addr ga inp outp (s_nout (g_strm ga))) Hlv Hst ltac:(rewrite Hwl; lia) HKx HOw HWin) as DP.
  unfold call_contract in DP.
  (* the window's bytes, from out's *)
  assert (Hw8 : u8arr usegs m' no (gz_bytes w)).
  { pose proof Hmem as (_ & Hou & _). pose proof (Hou Hol) as Ho.
    rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm ga))) (b_data (g_out ga))), gzbytes_app in Ho.
    apply u8arr_app in Ho. destruct Ho as [_ Ho2].
    unfold gz_bytes at 1 in Ho2. rewrite length_map, length_firstn in Ho2.
    replace (outp + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm ga))) (length (b_data (g_out ga))))) with no in Ho2
      by (unfold zlen in *; lia).
    unfold w. rewrite (lsub_tail _ _ (s_aout (g_strm ga))) by (unfold zlen in *; lia). exact Ho2. }
  rewrite Hwl in DP.
  destruct (gd_params gops d (s_aout (g_strm ga)) level strategy) as [[d' outb] rc] eqn:Egp.
  rewrite gret_mret in DP.
  pose proof (keep_intro _ Hhead) as KH. pose proof (keep_intro _ Hfields) as KF. pose proof (keep_intro _ Hmem) as KM.
  pose proof (keep_intro _ Hzs) as KZs. pose proof (keep_intro _ ZR) as KZR. pose proof (keep_intro _ Hw8) as KW.
  pose proof (keep_intro _ FR) as KFR. pose proof (keep_intro _ Henv') as KEnv. pose proof (keep_intro _ Hfr) as KFr.
  (* add a0,a1,136; mv a1,s1; mv a2,s2; jal deflateParams *)
  zstep. zstep. zstep. zstep.
  unfold keep in KH, KF, KM, KZs, KZR, KW, KFR, KEnv, KFr.
  eapply evt_cut.
  { eapply (sp_ret_inv (d', outb, rc) st). change (wz 130808) with (wz (gzio_callee_pc_u CDeflateParams)).
    eapply DP.
    - exact KEnv.
    - cbv beta. rewrite Hain, Eti, Eto, Eao in KZs.
      split; [exact KZs|]. split; [exact KZR|]. split; [exact KW|].
      split; [rewrite Hfile; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      apply kx_off_owned. exact HKo.
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR).
  cbv beta iota in HR. destruct HR as (He0 & Hrc & Hob & Hdbl & (p1' & p2' & Hzs2) & Hw2 & (b' & ZR2' & Hbb)).
  (* the stream's flag back at the handle's: live stays live (dparams_live), any flag weakens to false *)
  assert (ZR2 : zrd (gz_live ga) m2 (file + GZ_OFF_STRM) d').
  { destruct (gz_live ga) eqn:El.
    - rewrite (Hbb eq_refl) in ZR2'. exact ZR2'.
    - destruct b'; [exact (Hzrd_weak _ _ _ ZR2') | exact ZR2']. }
  replace (ret_pc (wz 127456)) with (wz 127456) by (apply bv_eq; vm_compute; reflexivity).
  destruct (sp_call_step c s st st m _ m2 sp ra s0 s1 s2 KFr Hfr2 KFR Esp) as (Hfr4 & FR4).
  set (g' := out_put outb (set_z (ZDef d') ga)).
  assert (Hlen2 : zlen (lput (b_data (g_out ga)) (s_nout (g_strm ga)) outb) = zlen (b_data (g_out ga)))
    by (apply lput_len; lia).
  assert (Eown : own (Some g') = own (Some ga)).
  { unfold g'. rewrite <- (sp_in_advance0 (set_z (ZDef d') ga)). eapply owned_defl; [exact Ez | exact Hdbl | exact Hlen2]. }
  rewrite Hfile in KH, Hzs2, ZR2.
  assert (Hrel' : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g').
  { unfold g'. rewrite <- (sp_in_advance0 (set_z (ZDef d') ga)). rewrite Hfile.
    eapply rel_defl; [exact Hcl | exact Hout | exact Epi | exact Epo | exact Ez | exact KH | exact KF | exact KM
                     | exact Hdisj | exact Hrng | exact Hlen | exact Hk2 | | | exact Hob | exact Hdbl | | exact ZR2 | exact Hw2].
    - intros bs off _ Ha. exfalso. exact (Ha Hain).
    - rewrite Hain. lia.
    - rewrite Hain. replace (ni + 0) with ni by lia. replace (0 - 0) with 0 by lia. exact Hzs2. }
  assert (Hok' : gz_ok g').
  { unfold g'. rewrite <- (sp_in_advance0 (set_z (ZDef d') ga)).
    apply gz_ok_defl; [exact Hgok | exact Hout | exact Hcl | exact Hlen | rewrite Hain; lia | exact Hob]. }
  assert (Hout' : out_ok g').
  { unfold g'. rewrite <- (sp_in_advance0 (set_z (ZDef d') ga)). apply out_ok_defl; [exact Hout | exact Hcl | exact Hob]. }
  assert (Hw' : w_ok g0 g').
  { split.
    - apply api_of_w.
      + exact Hmwa.
      + split; [intros E; exfalso; apply Hsz; exact E | intros Hd; exfalso; apply Hd; exact Hd0].
      + exact Hmsg.
      + exact Hout'.
      + intros Ha. exfalso. apply Ha. exact Hain.
      + intros _ Ha. exfalso. apply Ha. exact Hain.
      + intros Ha. exfalso. apply Ha. exact Hain.
      + exact Hsi.
      + exact Hsw.
    - split; [exact Emd|]. split; [exact Hmw|]. split; [exact Efd|]. split; [exact Hused | exact Hxp]. }
  (* mv a3,s1; mv a2,s2; mv a1,s0 *)
  zstep. zstep. zstep.
  apply evt_done. unfold sp_K. cbn [snd fst]. change (0 =? -1) with false. cbv iota.
  unfold sp_at. do 22 eexists. split; [reflexivity|].
  split; [split; [reflexivity | split; reflexivity]|]. split; [exact Hfc2|].
  split; [rewrite Eown; exact Henv2|]. split; [exact Hfr4|]. split; [exact FR4|].
  split; [|exact Hw'].
  split; [split; [exact Hfile | exact Hrel']|].
  intros g4 E. injection E as <-. split; [exact Hok' | split; [exact Hnz | exact Hhi]].
Qed.

(** gzsetparams' model from the seek check on (the buffers part), as [GzWrite.gzsetparams] has it. *)
Definition sp_inner (g1 : G) (level strategy : Z) : @M St (G * Z)%type :=
  if negb (g_size g1 =? 0) then
    gbind gops (if negb (s_ain (g_strm g1) =? 0) then gz_comp gops gfuel g1 Z_BLOCK else gret gops (g1, 0))
      (fun x => let '(ga, ra) := x in
        if ra =? -1 then gret gops (ga, -1)
        else match s_z (g_strm ga) with
             | ZDef d => let '(d', outb, _) := gd_params gops d (s_aout (g_strm ga)) level strategy in
                         gret gops (out_put outb (set_z (ZDef d') ga), 0)
             | _ => gunr gops
             end)
  else gret gops (g1, 0).

(** At 0x1f0d0, the model's case on the stream state. *)
Lemma sp_dp_model : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (g0 ga : G) (st : St)
    (ms : machine_state) level strategy,
  in_int level -> in_int strategy -> lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 ->
  0 <= lo -> g_size ga <> 0 -> g_direct ga = 0 -> s_ain (g_strm ga) = 0 ->
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1d0 (sp_R1 file level strategy) ga st ms ->
  implM usegs (match s_z (g_strm ga) with
               | ZDef d => let '(d', outb, _) := gd_params gops d (s_aout (g_strm ga)) level strategy in
                           gret gops (out_put outb (set_z (ZDef d') ga), 0)
               | _ => gunr gops
               end) st (sp_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 level strategy) ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 ga st ms level strategy
         Hlv Hst Hlo Hsp Hlo0 Hsz Hd0 Hain H.
  destruct (s_z (g_strm ga)) as [|d|i] eqn:Ez; [rewrite gunr_munr; apply implM_unr| |rewrite gunr_munr; apply implM_unr].
  pose proof (sp_dp ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 ga st ms level strategy d
                Hlv Hst Hlo Hsp Hlo0 Hsz Hd0 Hain Ez H) as E.
  destruct (gd_params gops d (s_aout (g_strm ga)) level strategy) as [[d' outb] rc].
  apply sp_gret. exact E.
Qed.

(** After gz_comp(state, Z_BLOCK): at 0x1f110 after its error, else at 0x1f0d0 with what deflateParams needs. *)
Definition sp_C (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (level strategy : Z) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f210
                        (fun _ _ _ a1 _ _ => a1 = Z_to_bv 64 file) (fst r) s' ms'
  else sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1d0
         (sp_R1 file level strategy) (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ g_direct (fst r) = 0 /\ s_ain (g_strm (fst r)) = 0.

(** At 0x1f0a8 (after the seek check): the buffers part, on to 0x1f0ec or 0x1f110. *)
Lemma sp_bufs : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (g0 g1 : G) (st : St)
    (ms : machine_state) level strategy,
  in_int level -> in_int strategy -> lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 ->
  0 <= lo -> wr_okf wr_ok s (Some g0) -> g_direct g1 = 0 ->
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1a8 (sp_R file level strategy) g1 st ms ->
  implM usegs (sp_inner g1 level strategy) st
    (sp_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 level strategy) ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 g1 st ms level strategy
         Hlv Hst Hlo Hsp Hlo0 Hwok Hd1 H. sp_laws.
  pose proof (Hstk_nn FGz_comp) as Hsn_c. pose proof (Hstk_nn FGz_zero) as Hsn_z.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof H as H0.
  destruct H0 as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & t3 & t4 & t5 & t6 &
                  F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Ha1 & Ha2 & Ha3) & Hfc & Henv' & Hfr & FR & Hf & Hw).
  subst r8 r9 r18 a1 a2 a3.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof Hw as (Hapi & Emd & Hmw & Efd & Hused & Hxp).
  destruct (Hapi g1 eq_refl) as (Hsrc & Hwa & _).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd; exact Hmw).
  destruct (Hwa Hmw1) as (Hfresh & Hroom & Hsi & Hmsg & Hout & Hflat & Hsw).
  pose proof Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                      & p1 & p2 & Hhead & Hzs & _ & Hmem & _).
  pose proof (keep_intro _ Hf) as Kf. pose proof (keep_intro _ Hw) as Kw. pose proof (keep_intro _ Henv') as KEnv.
  pose proof (keep_intro _ Hfr) as KFr. pose proof (keep_intro _ FR) as KFR.
  apply head_again_c4 in Hhead. unfold zs_head, GZ_OFF_STRM in Hzs.
  unfold sp_inner.
  destruct (Z.eq_dec (g_size g1) 0) as [Hsz0|Hsz].
  { (* no buffers: on to 0x1f0ec *)
    replace (negb (g_size g1 =? 0)) with false by (rewrite Hsz0; reflexivity). cbv iota.
    apply sp_gret.
    zstep. rewrite sx32_wz by lia. zstep. cbr K.
    apply evt_done. unfold keep in Kf, Kw, KEnv, KFr, KFR. unfold sp_K. cbn [fst snd]. change (0 =? -1) with false.
    cbv iota. unfold sp_at. do 22 eexists. split; [reflexivity|]. split; [split; [reflexivity| split; reflexivity]|].
    split; [exact Hfc|]. split; [exact KEnv|]. split; [exact KFr|]. split; [exact KFR|].
    split; [exact Kf | exact Kw]. }
  replace (negb (g_size g1 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity). cbv iota.
  destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Hain0|Hain1].
  { (* no input pending: deflateParams at once *)
    replace (negb (s_ain (g_strm g1) =? 0)) with false by (rewrite Hain0; reflexivity). cbv iota.
    apply sp_gbind. apply sp_gret.
    zstep. rewrite sx32_wz by lia. zstep. cbr K1.
    zstep. rewrite sx32_wz by lia. zstep. cbr K2.
    apply evt_done. cbv beta iota. change (0 =? -1) with false. cbv iota.
    unfold keep in Kf, Kw, KEnv, KFr, KFR.
    eapply sp_dp_model; [exact Hlv | exact Hst | exact Hlo | exact Hsp | exact Hlo0 | exact Hsz | exact Hd1 | exact Hain0
                        |].
    unfold sp_at. do 22 eexists. split; [reflexivity|]. split; [split; [reflexivity| split; [reflexivity | split; reflexivity]]|].
    split; [exact Hfc|]. split; [exact KEnv|]. split; [exact KFr|]. split; [exact KFR|].
    split; [exact Kf | exact Kw]. }
  (* input pending: gz_comp(state, Z_BLOCK) *)
  assert (Hain2 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Hsrc Hain1) as [off Eoff].
    destruct Hmem as (_ & _ & Hus & _). specialize (Hus Hain1). rewrite Eoff in Hus.
    specialize (Hroom Hsz Hain1). unfold in_off in Hroom. rewrite Eoff in Hroom. lia. }
  replace (negb (s_ain (g_strm g1) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hain1); reflexivity). cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := sp_C ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 level strategy).
  { unfold implM. apply impl_from_evt.
    zstep. rewrite sx32_wz by lia. zstep. cbr K1.
    zstep. rewrite sx32_wz by lia. zstep. cbr K2.
    (* li a1,5; mv a0,s0; jal gz_comp *)
    zstep. zstep. zstep.
    ileave.
    unfold keep in Kf, Kw, KEnv, KFr, KFR.
    eapply implM_post_evt_c3.
    { pose proof (Hcomp g1 file Z_BLOCK) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC; [unfold Z_BLOCK; lia | exact Hmw1 | exact Hfresh | exact Hmsg | exact Hout | exact Hain2 | exact KEnv
                 | | | | exact Hfc].
      - split; [split; [exact Kf | reflexivity] |]. split; [rewrite gzw_wz; reflexivity|].
        split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ KFr (Hwok g0 eq_refl Hmw))|].
        intros bs off ua Eu Ha. destruct (Hsrc Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
      - rewrite Esp. lia.
      - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp. }
    intros [ga rr] st2 ms2 Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                       Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
    subst ms2.
    destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & Hsz3 & Hxc & Hok3 & Hd3 & Hs03).
    cbn [fst snd] in *.
    replace (ret_pc (wz 127428)) with (wz 127428) by (apply bv_eq; vm_compute; reflexivity).
    destruct (sp_call_step c s st st2 m _ m3 sp ra s0 s1 s2 KFr Hfr3 KFR Esp) as (Hfr4 & FR4).
    assert (Hw3 : w_ok g0 ga).
    { eapply (w_ok_back g0 g1 ga); [exact Kw | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3 | lia | lia
                                   | exact (fun _ H => False_ind _ (H Hs03))]. }
    rewrite gzw_wz in He0. subst e0.
    (* li a2,-1; mv a1,s0; beq a0,a2 *)
    destruct Hr01 as [Er|Er]; rewrite Er.
    - zstep. zstep. zstep. first [if_lit | brf Kr].
      apply evt_done. unfold sp_C. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      pose proof (Hok3 Er) as Ha3.
      split; [|split; [rewrite (Hsz3 Hsz); exact Hsz|split; [rewrite Hd3; exact Hd1| exact Ha3]]].
      unfold sp_at. do 22 eexists. split; [reflexivity|].
      split; [split; [reflexivity| split; [reflexivity | split; reflexivity]]|].
      split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|]. split; [exact FR4|].
      split; [exact Hf3 | exact Hw3].
    - zstep. zstep. zstep. first [if_lit | brf Kr].
      apply evt_done. unfold sp_C. cbn [fst snd]. change (-1 =? -1) with true. cbv iota.
      unfold sp_at. do 22 eexists. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|]. split; [exact FR4|].
      split; [exact Hf3 | exact Hw3]. }
  intros [ga rr] st2 ms2 HC2. unfold sp_C in HC2. cbn [fst snd] in HC2. cbv beta iota.
  destruct (rr =? -1) eqn:E2.
  - apply sp_gret. apply evt_done. unfold sp_K. cbn [fst snd]. change (-1 =? -1) with true. cbv iota. exact HC2.
  - destruct HC2 as (HC2 & Hsz2 & Hd2 & Ha2).
    eapply sp_dp_model; [exact Hlv | exact Hst | exact Hlo | exact Hsp | exact Hlo0 | exact Hsz2 | exact Hd2 | exact Ha2
                        | exact HC2].
Qed.

(** After the seek check (and gz_zero): at 0x1f110 after gz_zero's error, else at 0x1f0a8, the handle still not
    direct. *)
Definition sp_J (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (level strategy : Z) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f210
                        (fun _ _ _ a1 _ _ => a1 = Z_to_bv 64 file) (fst r) s' ms'
  else sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f1a8
         (sp_R file level strategy) (fst r) s' ms'
       /\ g_direct (fst r) = 0.

(** The parameter compares: a C int against a field loaded by lw. *)
Lemma sp_param_eq : forall v k, in_int v -> - 2 ^ 31 <= k < 2 ^ 31 ->
  bv_unsigned (gzw v) = Z.land k 18446744073709551615 -> v = k.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  ltac2:(KReplay.run1z (kr_t_UGzSetparams ()) [] "##xRp%1p%2p'2g0000S10Q10g000Nf1O1g001aS11g002<S12g002Xg0035S13g003RS14g0040S15g004US16O1O1S17Q!s@$5:S18Q!s%,!sD$!sH%9O1S1:O2S1;O1S1<f1O2g005_S1=f1Q1;O2!s7$6;S1>!td%6US1?g007?S1@Q15!s%4!tK&AO1S1B!t7'CO1S1Dg007]S1Ef3O!t7%8mS1Ff2Q14Q!tq0!s%~!s%m9!vf'!s$~!s$8S1GO2O3g009KS1Hg009gQ1DO1S1IQ1Ef4O1Q1IQ!wx$Q1?Q1Df0O2Q1Ff4Q1GO2S1JO3i201bpB0120f0g00:JS1KQ1Df4O2S1Lg00;0f4O1O6!so/Q1L!sp%3!sp$O3Q1H!sC-!sg$5O2O2!s;$>Q10f0Q1Ff5!sU&i211z!tD$1!tD$<?S1Mf5Q13Q!zm$Q!y@%NO2S1OO2S1Pg00<_f5!tW/PQ1J!tH,Ff5g00>9Q1NO1!tG-Q1Mf7Q!sl%Qf0O3!tE'Q!s{$>Wf5Q1Ng00?:S1R!tM$!tE$SQ1=g00?bS1TQ17O2S1UQ12Q1T!sG&VQ1=!s4$!t%$WpB1!}l$X!s/'Y!sT'!sb$Zg00@@S1[g00@\S1\!t8%f1!t_$000i222Ha!tk$2S1]Q1ZQ1[!si'!t1$^!t$%pB1!sI$_Q!t}&!}o$`Q!tm,:O2!tj';O2!t^'a!s/'b!t&'!tR%:!tR,!tL'c!tL1!sk+!tI'dg00A@S1ef:!tj&f!sR%f!tZ$gQ1^!sb'Mf<!sI$!si-!tS$hf2g00B1S1ig00BKg00C1!vM'O2Q1UeS1jO1S1kQ1af5Q!s3%lQ1Xg00CRS1mg00D2S1nO1g00D^S1oQ!s3&E>S1pQ10!s3%\S1q!s3'F:S1rg00F^S1s!s;'GIS1tg00GhS1uQ1ug00HHS1vg00HhS1w!#5H$ISS1x!yg$TO2S1yg00J6S1zQ!s<&NO2O4g00J]S1{O7g00K=Q!t3&Q1vO2S1|g00K_f0f2Q!um$LQS1}g00M1S1~O2!zo$!s6$Qf0f!u|$~O3dg00N=!tG%f1O3O4S20i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1Vf0i267__arith!s<$6i276__sat4!s6$7i28!s6%2!s6$8i29!s6%0!s6$9i2:!s6%1!s6$:!sL';!s<%3!s6$;!sr%O3!}_,Mf6!xr$Q1PO3g00N\S21!}K$Q1e!sB+!yV$6O2S22!yV08!yV6Q1SQ1YQ1]Q1_Q1`Q1bQ1cQ1dQ1e!z-&!sv&<O!ss1>!ss8kQ1aQ!yr$Q1m!y[$Q!yc&Q!y^&Q!yY,O!xD-tQ!yG$Q1vQ1r!s=9!yT&OaS23!v+$!yD%7O2S24Q1DO3S25g00PDS26Q1yO4Q1{O7O6Q1|Q2!w@%!vx%4!x:'!vt%OQ1T!vm$Pk!u>%f!sS%6S27!wJ%!wf%!x&%!wx/!wn/i2<!x+%5!s6$<O3!#7V%7g00QHS28g00QeS29Q1Og00RBS2:!#6O%O2Q1QO2O3S2;Q!x@-7!wH/!u_$<!wK09!#3;$2=O2S2>!xFK=!s|/=!xF2?!xF6g00R_S2?!xc&!s`&>!s`/2:f@!s`6f3!#3u$2@Q1af6!s3&AQ1XQ!vt&<!vb-!vz<!sP%i2=!w$%6!s6$=O3Q2;g00SPS2B!v&$Q1e!{L&!tr&8O2S2C!uW0:!zw72?!vj&!s^&9O2S2D!uU0;!|LR?!sv/?!w+2A!tS:@!s[/@O2S2E!tS0B!s^8@Q1aQ!vt%!}+B!|k@Q1yg00T7S2FQ25!|M&!|K=W!|5'!x6/S2G!x9G!x/%i2>!x?%!s<%>O3Q11Q2>Q1=Q2!zd%O2S2HQ!xM-!wm&!wc/1M!wc92?!x[&Q!#<7-2:!#<77!x9?!w\&!wR/1M!wR:?!xJ&!x2&AO2S2I!tL0C!s^8!vUN!vK+2HQ1fQ1hQ2?!ux&!tD&;!}Q2=!ugR!u9&!u//1M!u/:?!v#&!tI&B!tI2D!zpD0!s%2g00T^S2JQ1ng00U>S2Kg00UjS2L!sD%VSS2M!s1%W<S2NQ!s%4g00W[S2OO1O1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO2S2VQ!s~'X:S2W!s1&c!s-%YD!#N>$2S2XQ!tC$Q2TO2S2YO3S2Z!sa%Q!s\$Q!sH,SO2S2[O3!s6'OO2S2\O3O3O3g00YbS2]!tD+ZN!s-%[7!uu$4!#Oi6!s%~!s%dCO1!s$~!s$=2Q2\O3S2^!wK:NQ2U!x$%_O3!sJ'!x[&Q2Y!s/'!sS%RO2!s1'QO2!wp%!wt&[`S2`!#47$aQ!zT$Q2K!tB4VO3S2b!t+4[Q!xf'Q!xa'Q!u$,_!s/'!s_+Z!s_-!t]%P!t]/Q!tX'c!tX'!s/+a!s/4!sJ~!sJ~!sJY!#;=%!vH,!s$YQ!#Lh+\LS2d!wH$!s+,g00\jS2eQ10f3O2f6!#<M&O4f2!sO'!sD$5!sD1O4f1!so/!sL&4!sj26!sD06!sj3O4!#Gc,]HS2f!#=b7!s=:!#>8AQ1zg00]lS2g!s7$6O2S2h!#>C%S2ig00^OS2jQ1uO1!t2]!#??+S2kQ!su'!s^G!te%5Q18!s+$!#^T$2l!~A%m!#Ic&8O8Q!tsB!s=;i!s_D!u#WBO2S2n!tme!vAP!#:Q%o!w1+p!uRx8Q!wF'q!wFf!tr{1A!tr%r!v++s!tuFg00_1S2t!tX9s!tPA2rQ!#Gj-O7Q!|G_2oQ26g00_US2u!#45$`8S2v!sB$5Q2qO3Q2rO3!#I$&!t:`hQ26Q!t5$Q!t0,mO3Q2n!t0jn!t0$r!srJ!wH:!#U{A`[!t9$3!s+$4Q1@!#h+$3S2wO2S2x!y7$!|,'!wDEFQ2w!x:L!u$VQ!t`&h!t`Ih!t`;!xIGo!}a-!s$3!#OS:i2?4__x1pB012?i2@4__x2!s4$@i2A4__x!#g4$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__x6!s4$DQ1!#Io2!#J`%0!#J`$2!#Kt1!sB$1!#J|,f5O!sI73!se&D!sB64!sB&C!sB11Q2<Q1=!#Z',>Q10f6Q28Q29Q1Of:O2f8!#Z?$yQ2y!sG&9f:!#Qi$12Q1<f9O2Q1=f9!#rE%S2zQ2z!sQ&:f;O3!tD/!s+V12?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q2:fE!#N{%:fF!#NW%M!s:'1M!s:&fEfFf3f4f9f:f;f=f>f?fCfDO@!x_$6!#Pw,7!#QILi2E!#T~$!sN%Ei2F2H!ye%Fi2G1H!s1$Gi2H2Dk!s2$Hi2I2Dv!s2$Ii2J1E!s1$J!s+1012Ji2K2Hk!s2$Ki2L2Hv!s2$Li2M1!s=%Mi2N1!s<%No").
Qed.

Lemma sp_param_neq : forall v k, bv_unsigned (gzw v) <> Z.land k 18446744073709551615 -> v <> k.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros v k N E. apply N. subst k. rewrite gzw_wz, unsigned_lit_wrap.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

(** gzsetparams' model once the parameters differ, as [GzWrite.gzsetparams] has it. *)
Definition sp_rest (g : G) (level strategy : Z) : @M St (option G * Z)%type :=
  gbind gops (gz_seek_pending gops gfuel g) (fun x => let '(g1, r1) := x in
    if r1 =? -1 then gret gops (Some g1, g_err g1)
    else gbind gops (sp_inner g1 level strategy) (fun y => let '(g2, r2) := y in
      if r2 =? -1 then gret gops (Some g2, g_err g2)
      else gret gops (Some (set_strategy strategy (set_level level g2)), Z_OK))).

(** From 0x1f084 (after gz_error, the parameters differing): the pending seek's gz_zero (on [skip]), the buffers
    part ([sp_bufs]) and the two ends. *)
Lemma sp_main : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (g0 g : G) (st : St)
    (ms : machine_state) level strategy,
  in_int level -> in_int strategy -> gz_room (Some g0) 0 -> wr_okf wr_ok s (Some g0) -> g_direct g = 0 ->
  env c s m (own (Some g0)) sp tp lo -> lo <= bv_unsigned sp - stack_of FGzsetparams -> bv_unsigned sp mod 16 = 0 ->
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f184 (sp_R file level strategy) g st ms ->
  implM usegs (sp_rest g level strategy) st
    (sp_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0) ms.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 g st ms level strategy
         Hlv Hst Hroom Hwok Hd0 Henv Hlo Hsp H. sp_laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_zero) as Hsn_z.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Ha1 & Ha2 & Ha3) & Hfc & Henv1 & Hfr1 & FR & Hf1 & Hw).
  subst r8 r9 r18 a1 a2 a3.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi.
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof Hw as (Hapi & Emd & Hmw0 & Efd & Hused & Hxp).
  assert (Hmw : g_mode g = GZ_WRITE) by (rewrite Emd; exact Hmw0).
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & Hsi & Hmsg & Hout & Hflat & Hsw).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as (_ & _ & _ & _ & _ & Esk1 & _). subst skip1.
  clear Hzs1 Hfields1 Hmem1 Hz1.
  apply head_again_c4 in Hhead1.
  unfold sp_rest. rewrite gbind_mbind.
  eapply implM_bind with (Q1 := sp_J ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 level strategy).
  { (* the pending seek: ld a0,112(a1); beqz a0 *)
    unfold implM. apply impl_from_evt.
    zstep. zstep. brf Kk.
    - (* no seek pending: 0x1f0a8 *)
      assert (Kk0 : g_skip g = 0).
      { sp_kclean Kk. rewrite ?unsigned_lit_wrap in Kk. rewrite ?Z.mod_small in Kk by lia. lia. }
      clear Kk.
      ileave. unfold gz_seek_pending.
      replace (negb (g_skip g =? 0)) with false by (rewrite Kk0; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold sp_J. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      split; [|exact Hd0].
      unfold sp_at. do 22 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split;
              reflexivity]]]]|].
      split; [exact Hfc|]. split; [exact Henv1|].
      split; [exact Hfr1|]. split; [exact FR|]. split; [exact Hf1 | exact Hw].
    - (* a seek pending: gz_zero(state) *)
      assert (Kk0 : g_skip g <> 0) by (intros E; apply Kk; rewrite E; reflexivity).
      clear Kk.
      (* mv a0,s0; jal gz_zero *)
      zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk0).
      assert (Ug : gz_used g = x_pos (g_x g) + g_skip g).
      { unfold gz_used. rewrite (gz_ok_seek _ Hgok). replace (g_skip g =? 0) with false
          by (symmetry; apply Z.eqb_neq; exact Kk0). reflexivity. }
      assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
      { pose proof (Hroom g0 eq_refl) as Hr. fold (gz_used g0) in Hr. lia. }
      eapply implM_post_evt_c3.
      { pose proof (Hzero g file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
        eapply HZ.
        - pose proof Hgok as Hgsk. unfold gz_ok in Hgsk.
          destruct Hgsk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _). lia.
        - exact Hmw.
        - exact Hrm.
        - exact Hfresh.
        - exact Hmsg.
        - exact Hout.
        - exact Hsrc.
        - exact Hroom0.
        - exact Henv1.
        - split; [split; [exact Hf1 | reflexivity] |].
          rewrite Efd. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 (Hwok g0 eq_refl Hmw0)).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc. }
      intros r st' ms' Hpost.
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & Hd3 & Hxz & _ & _ & _ & _ & Hs03).
      replace (ret_pc (Z_to_bv 64 127380)) with (Z_to_bv 64 127380) by (apply bv_eq; vm_compute; reflexivity).
      destruct (sp_call_step c s st st' m _ m3 sp ra s0 s1 s2 Hfr1 Hfr3 FR Esp) as (Hfr4 & FR4).
      assert (Hw3 : w_ok g0 (fst r)).
      { eapply (w_ok_back g0 g (fst r)); [exact Hw | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3 | lia | lia
                                         | exact (fun _ H => False_ind _ (H Hs03))]. }
      rewrite gzw_wz in He0. subst e0.
      (* mv a3,s1; mv a2,s2; li a4,-1; mv a1,s0; beq a0,a4 *)
      destruct Hr01 as [Er|Er]; rewrite Er.
      + (* gz_zero done: 0x1f0a8 *)
        zstep. zstep. zstep. zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold sp_J. rewrite Er. change (0 =? -1) with false. cbv iota.
        split; [|rewrite Hd3; exact Hd0].
        unfold sp_at. do 22 eexists. split; [reflexivity|].
        split; [split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split;
                reflexivity]]]]|].
        split; [exact Hfc3|]. split; [exact Henv3|].
        split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3 | exact Hw3].
      + (* gz_zero failed: 0x1f110 *)
        zstep. zstep. zstep. zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold sp_J. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold sp_at. do 22 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|].
        split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3 | exact Hw3]. }
  intros [g1 r1] st1 ms1 HJ1. unfold sp_J in HJ1. cbn [fst snd] in HJ1. cbv beta iota.
  destruct (r1 =? -1) eqn:E1.
  { apply sp_gret. exact (sp_fin_err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g0 g1 st1 ms1
                            Henv Hlo32 Hlo0 HJ1). }
  destruct HJ1 as (HJ1 & Hd1).
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := sp_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 level strategy).
  { exact (sp_bufs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 g1 st1 ms1 level strategy
             Hlv Hst Hlo Hsp Hlo0 Hwok Hd1 HJ1). }
  intros [g2 r2] st2 ms2 HK2. unfold sp_K in HK2. cbn [fst snd] in HK2. cbv beta iota.
  destruct (r2 =? -1) eqn:E2.
  - apply sp_gret. exact (sp_fin_err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g0 g2 st2 ms2
                            Henv Hlo32 Hlo0 HK2).
  - apply sp_gret. exact (sp_fin_ok ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g0 g2 st2 ms2
                            level strategy Henv Hlo32 Hlo0 Hlv Hst HK2).
Qed.

(** After gz_error(state, Z_OK, NULL): at 0x1f04c, s0 the handle, s1 the level, s2 the strategy; the handle is the
    entry's with x.have, err and msg as gz_error left them. *)
Definition sp_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file level strategy : Z) (g0 : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  sp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f14c
    (fun r8 r9 r18 _ _ _ => r8 = wz file /\ r9 = gzw level /\ r18 = gzw strategy) g' s' ms'
  /\ exists h e, g' = set_msg None (set_err e (set_have h g0)).

(* an entry check's Z_STREAM_ERROR inside the frame (zlib 1.4: the frame comes first), the handle as it came *)
Local Ltac sp_err14 Hpop Henv1 FR Hfc Hfr1 Hf1 Hapi :=
  apply sp_gret; apply evt_done;
  unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
  split; [eapply Hpop; [exact Henv1 | exact FR | reflexivity]|];
  split; [exact Hfr1|]; split; [apply keeps_nil|];
  split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity] | exact Hf1]|];
  split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|];
  split; [apply gz_step_same; lia | exact Hapi].

Theorem gzsetparams_ok_if : (forall g : G, gz_ok g -> in_int (g_again g)) -> gzsetparams_s.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  intros Hag.
  unfold gzsetparams_s, gz_contract, call_contract. intros f file level strategy Hlv Hst Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Ha1 & Ha2 & Hwok) Hlo Hsp Hfc.
  subst a1 a2. unfold gzio_pc_u. sp_laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_error) as Hsn_e.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst0 as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  (* the frame: add sp,sp,-32; sd ra / s0 / s1 / s2 *)
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 32%nat Hst0.
  apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 5 zstep.
  unfold keep in Kf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf1 : gzf' s mm file f);
    [ eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
        [exact Kf | intros g' E; exact (proj1 (Hapi g' E)) | exact MU | exact WM | apply stack_disj_c3; exact Hssep]
    | ];
    assert (Henv1 : env c s mm (own f) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo Henv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]])
  end.
  clear MU WM.
  assert (Hpop : forall s' (m' : mem) O cs,
            env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo -> rw_cells usegs m' (bv_unsigned sp + -32) cs ->
            cells_size cs = 32%nat -> env c s' m' O sp tp lo).
  { intros s' m' O cs He FR' Hcs. eapply (Lpop _ _ _ _ _ _ _ _ _ _ _ He Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR') as Hs2. rewrite Hcs in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    pose proof Hf1 as Hf1c. destruct Hf1c as [Hfile _]. cbn in Hfile. subst file.
    (* mv s0,a0; li a0,-2; beqz s0; the epilogue *)
    zstep. zstep. zstep. first [if_lit | cbr K]. do 6 zstep. ileave.
    unfold gzsetparams. apply sp_gret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [eapply Hpop; [exact Henv1 | exact FR | reflexivity]|].
    split; [exact Hfr1|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity] | exact I]|].
    split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|].
    split; [apply gz_step_same; lia | intros g' E; discriminate]. }
  (* a handle *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof (Hag g Hgok) as Hag0. unfold in_int in Hag0.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Ok26).
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  rewrite <- Hfile1 in Hal.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hzs1 Hfields1 Hmem1 Hz1.
  apply head_again_c4 in Hhead1.
  (* mv s0,a0; li a0,-2; beqz s0 *)
  zstep. zstep. zstep. br K0.
  zstep. zstep. ubr KA.
  (* mode: lw a3,24(s0); lui a4; addw a4; bne *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: Z_STREAM_ERROR *)
    do 6 zstep. ileave. unfold gzsetparams.
    replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite orb_true_l. sp_err14 Hpop Henv1 FR Hfc Hfr1 Hf1 Hapi. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* 0x1f014 (the direct test), reached with err 0 or with a retry pending; a3 holds what was tested last: abstract
     the leaf holding the loaded mode, and move pc there *)
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?xF _ ?xfc ?xo ?xm ?xrom) =>
    lazymatch R with
    | context CR [Some (Z_to_bv 64 (g_mode g))] =>
      assert (TAIL : not_writing g = false -> forall a3v : word,
                     ltac:(let R' := context CR [Some a3v] in
                           exact (evt sg Q (MS R' xF (Z_to_bv 64 127252) xfc xo xm xrom))))
    end
  end.
  { intros Hnw a3v.
    (* direct: lw a3,64(s0); beqz a3 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    2:{ (* direct: Z_STREAM_ERROR *)
      do 6 zstep. ileave. unfold gzsetparams. rewrite Hnw.
      replace (g_direct g =? 0) with false.
      2:{ symmetry. apply Z.eqb_neq. intros E. apply K4. rewrite E. reflexivity. }
      cbn [orb negb]. sp_err14 Hpop Henv1 FR Hfc Hfr1 Hf1 Hapi. }
    assert (Hd0 : g_direct g = 0).
    { change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
      apply (mod64_int_eq_l _ _ K4); lia. }
    clear K4.
    (* mv a0,s0; mv s1,a1; li a1,0; mv s2,a2; li a2,0; jal gz_error *)
    do 6 zstep. ileave.
    unfold gzsetparams. rewrite Hnw.
    replace (g_direct g =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hd0).
    cbn [orb negb].
    rewrite gbind_mbind.
    eapply implM_bind with
      (Q1 := sp_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file level strategy g).
    { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
      unfold keep in Khead1, Kzs1, Kfields1, Kmem1, Kz1.
      pose proof Kmem1 as (_ & _ & _ & Hpath1 & _).
      assert (HA0 : 0 < addr (g_self g)) by lia.
      assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
      rewrite Hfile1 in Kzs1, Kz1.
      destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
      pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                    pad01 pad11 ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi Ok25 (path_in_nomsg dblocks iblocks g)
                    (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok (msg_rng addr dblocks iblocks g Hrng1)) as EC.
      cbv zeta in EC. unfold call_contract in EC.
      pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
      eapply implM_mono.
      { change (Z_to_bv 64 97420) with (Z_to_bv 64 (gzio_pc_u FGz_error)).
        eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc].
        - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpath1) Ok24)|].
          split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
        - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp. }
      intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
      destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
      pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
      replace (ret_pc (Z_to_bv 64 127308)) with (Z_to_bv 64 127308) by (apply bv_eq; vm_compute; reflexivity).
      destruct (sp_call_step c s s st2 m _ m2 sp ra s0 s1 s2 Hfr1 Hfr2 FR Esp) as (Hfr3 & FR3).
      pose proof (rel_err0_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                    _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                    pad01 pad11 p11 p21 Hmw Hsrc Kzs1 Kfields1 Kmem1 Kz1 Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
      rewrite <- Hfile1 in Hrel2.
      assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
      { split; [split; [exact Hfile1 | exact Hrel2] |]. intros g0 E. injection E as <-.
        split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
        unfold GZ_STATE_SIZE. split; lia. }
      assert (Hw1 : w_ok g (set_msg None (set_err err' (set_have have' g)))).
      { split; [exact (api_ok_err0 g have' err' Hmw Hapi)|]. split; [reflexivity|]. split; [exact Hmw|].
        split; [reflexivity|]. split; apply Z.le_refl. }
      split; [| exists have', err'; reflexivity].
      unfold sp_at. do 22 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; reflexivity]|]. split; [exact Hfc2|]. split; [exact Henv2|].
      split; [exact Hfr3|]. split; [exact FR3|]. split; [exact Hf2| exact Hw1]. }
    intros g1 st1 ms1 [HE (h1 & e1 & ->)]. unfold sp_at in HE.
    destruct HE as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & w3 & w4 & w5 & w6 &
                    F2 & fc2 & m2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2).
    subst q8 q9 q18.
    set (g1 := set_msg None (set_err e1 (set_have h1 g))).
    destruct (proj2 Hf2 g1 eq_refl) as [Hgok1 _].
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                       & pad02 & pad12 & p12 & p22 & Hhead2 & _).
    apply head_again_c4 in Hhead2.
    unfold implM. apply impl_from_evt.
    (* mv a3,s1; mv a2,s2; mv a1,s0; lw a0,96(s0); bne s1,a0 *)
    zstep. zstep. zstep. zstep. rewrite sx32_wz by (unfold g1; cbn; lia). zstep. brf K5.
    { (* a new level: 0x1f084 *)
      apply sp_param_neq in K5.
      ileave. cbv beta iota.
      replace (level =? g_level g1) with false by (symmetry; apply Z.eqb_neq; exact K5).
      cbn [andb].
      eapply (sp_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g g1);
        [exact Hlv | exact Hst | exact Hroom | exact Hwok | unfold g1; cbn; exact Hd0 | exact Henv | exact Hlo
        | exact Hsp | ].
      unfold sp_at. do 22 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split;
              reflexivity]]]]|].
      split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact FR2|].
      split; [exact Hf2 | exact Hw2]. }
    pose proof (sp_param_eq level (g_level g1) Hlv ltac:(unfold g1; cbn; lia) K5) as Elv. clear K5.
    (* lw a0,100(a1); bne a2,a0 *)
    zstep. rewrite sx32_wz by (unfold g1; cbn; lia). zstep. brf K6.
    { (* a new strategy: 0x1f084 *)
      apply sp_param_neq in K6.
      ileave. cbv beta iota.
      replace (level =? g_level g1) with true by (symmetry; apply Z.eqb_eq; exact Elv).
      replace (strategy =? g_strategy g1) with false by (symmetry; apply Z.eqb_neq; exact K6).
      cbn [andb].
      eapply (sp_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g g1);
        [exact Hlv | exact Hst | exact Hroom | exact Hwok | unfold g1; cbn; exact Hd0 | exact Henv | exact Hlo
        | exact Hsp | ].
      unfold sp_at. do 22 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split;
              reflexivity]]]]|].
      split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact FR2|].
      split; [exact Hf2 | exact Hw2]. }
    pose proof (sp_param_eq strategy (g_strategy g1) Hst ltac:(unfold g1; cbn; lia) K6) as Est. clear K6.
    (* the same parameters: li a0,0; the epilogue; Z_OK *)
    zstep. do 6 zstep. ileave. cbv beta iota.
    replace (level =? g_level g1) with true by (symmetry; apply Z.eqb_eq; exact Elv).
    replace (strategy =? g_strategy g1) with true by (symmetry; apply Z.eqb_eq; exact Est).
    cbn [andb].
    apply sp_gret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
    split; [eapply Hpop; [exact Henv2 | exact FR2 | reflexivity]|].
    split; [exact Hfr2|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity] | exact Hf2]|].
    split; [cbn [snd]; unfold Z_OK; lia|].
    destruct Hw2 as (Hapi1 & Emd1 & _ & Efd1 & Hu1 & Hx1).
    split; [|exact Hapi1].
    split; [intros E; discriminate|]. intros g3 g3' E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Emd1|]. split; [exact Efd1|]. unfold g1 in *. split; lia. }
  (* err: lw a3,120(s0); beqz a3 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K2.
  - (* no error: 0x1f014 *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K2. rewrite Z.land_ones in K2 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K2); lia. }
    apply TAIL. unfold not_writing. rewrite Hmw, Hew. reflexivity.
  - (* an error: again, lw a3,76(s0); beqz a3 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K3.
    + (* not a retry: Z_STREAM_ERROR *)
      do 6 zstep. ileave. unfold gzsetparams.
      replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K2. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
            apply (mod64_int_eq_l _ _ K3); lia. }
      rewrite orb_true_l. sp_err14 Hpop Henv1 FR Hfc Hfr1 Hf1 Hapi.
    + (* a retry pending: 0x1f014 *)
      apply TAIL. unfold not_writing. rewrite Hmw.
      replace (g_err g =? Z_OK) with false
        by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K2; rewrite E; reflexivity).
      replace (g_again g =? 0) with false
        by (symmetry; apply Z.eqb_neq; intros E; apply K3; rewrite E; reflexivity).
      reflexivity.
Qed.

(** gzsetparams' statement as GzContracts states it, at zlib 1.4 over the zlib 1.4 gz model: the [again] premise is gz_ok's
    26th conjunct (r59 gzok26). *)
Theorem gzsetparams_ok_s : gzsetparams_s.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err.
  apply gzsetparams_ok_if. intros g H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & H). exact H.
Qed.

Theorem gzsetparams_ok :
  gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof using Hstk_dp Hstk_comp Hstk_zero Hcstk_nn Hstk_nn DPARAMS Hcomp Hzero Hzri_frame Hzrd_weak Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret Hzrd_keep Hzri_keep ERR Hstk_err. exact gzsetparams_ok_s. Qed.

End SP.
