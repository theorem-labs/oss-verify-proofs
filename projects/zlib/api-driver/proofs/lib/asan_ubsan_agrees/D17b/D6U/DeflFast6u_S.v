(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the safety predicate.
   What each loop iteration and the tail need of the model state, in DeflFast6u_M's block split: [fstep_ok] (the fill),
   [fhash_ok] (INSERT_STRING and longest_match, lm_ok6 as deflate_slow's), [fdisp_ok] (the match / literal and the
   loop's flush), [ftail_ok] (the last flush); [fast_safe6u] is the lz contract's SAFE, as huff_safe6u /
   slow_safe6u. The bridge from DeflInvFast's run invariant is a separate file. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
(*         (E16 raw deflate,           ): fstep_ok's fill conjunct asks rb_wrap (wrap 0 or 1), not wrap 1. *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section P.
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Variables (ws hs : Z).
  Local Abbreviation flush_ok := (flush_ok6 FBSAFE).

  (* the dispatch at X (after the hash insert and longest_match): a match stays inside the lookahead and its distance
     inside the window (d_code's table), the window has MIN_LOOKAHEAD bytes past strstart, and a full sym_buf flushes *)
  Definition fdisp_ok (X : deflate_state) : Prop :=
    strip_inv X /\ 1 <= ds_lookahead X <= 2 * ws /\ ds_strstart X + 262 <= 2 * ws
    /\ (3 <= ds_match_length X -> ds_match_length X <= ds_lookahead X /\ fdist_D X < 32768)
    /\ (ds_sym_next X + 3 = ds_sym_end X -> flush_ok (fst (fdisp X)) 0).

  (* after the fill: INSERT_STRING (lookahead >= MIN_MATCH), longest_match when it runs, then the dispatch *)
  Definition fhash_ok (s1 : deflate_state) : Prop :=
    strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws /\ ds_strstart s1 + 262 <= 2 * ws
    /\ (fl_cond (fst (st_hash s1)) (snd (st_hash s1)) = true -> lm_ok6 (fst (st_hash s1)) (snd (st_hash s1)))
    /\ fdisp_ok (st_lmf (fst (st_hash s1)) (snd (st_hash s1))).

  Definition fstep_ok (s : deflate_state) (flush : Z) : Prop :=
    0 <= ds_lookahead s <= 2 * ws
    /\ (ds_lookahead s < 262 -> fw_wf ws hs s /\ rb_wrap (ds_wrap s) /\ BSI s)
    /\ 0 <= ds_lookahead (fst (st_fill s flush)) <= 2 * ws
    /\ (snd (st_fill s flush) = None -> fhash_ok (fst (st_fill s flush))).

  Fixpoint floop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
    match fuel with
    | O => False
    | S f => fstep_ok s flush
             /\ match snd (f_body s flush) with
                | LCont => floop_ok f (fst (f_body s flush)) flush
                | _ => True
                end
    end.

  Lemma floop_ok_S : forall f s flush,
    floop_ok (S f) s flush
    = (fstep_ok s flush /\ match snd (f_body s flush) with LCont => floop_ok f (fst (f_body s flush)) flush | _ => True end).
  Proof. reflexivity. Qed.

  (* the tail after the loop broke: insert := min(strstart, 2), then the last flush *)
  Definition ftail_ok (s : deflate_state) (flush : Z) : Prop :=
    0 <= ds_strstart s < 2 ^ 31 /\ - 2 ^ 62 <= ds_block_start s < 2 ^ 62 /\ 0 <= ds_sym_next s < 2 ^ 31
    /\ (flush = Z_FINISH -> flush_ok (tail_st s) 1)
    /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> flush_ok (tail_st s) 0).
End P.

Definition fast_safe6u (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  floop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_fast_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => ftail_ok FBSAFE (fst (deflate_fast_loop (lz_fuel ds) ds flush)) flush
     end.

End FXG.
