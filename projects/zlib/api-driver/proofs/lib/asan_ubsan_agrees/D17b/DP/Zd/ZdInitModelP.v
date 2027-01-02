(*         (Part D, ZD_P_SMALLS,           ): the P twin of                    (                           the image's modules and names; the hook / walk P twins of pc-inflate and mmap-port). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER C, part 2: the model's run. On accepted parameters,
   deflateInit2_m under [hooksD req_fa garb] from a fresh ghost at tick n is a function of the five schedule bits
   (state, window, prev, head, pending_buf): its result [di_res] and its log [di_log] (in replay order) — the state's
   denial alone, or the five allocation events, then (some array denied) deflateEnd's frees of what was granted. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitHookP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.   (* image free: oZF, de_d, de_lb, de_slot, de_rc (qualified only) *)
Import ListNotations.
Open Scope Z_scope.

(** the five ticks after n *)
Definition tk1 (n : Z) : Z := DslBytes.m32 (n + 1).
Definition tk2 (n : Z) : Z := DslBytes.m32 (tk1 n + 1).
Definition tk3 (n : Z) : Z := DslBytes.m32 (tk2 n + 1).
Definition tk4 (n : Z) : Z := DslBytes.m32 (tk3 n + 1).
Definition tk5 (n : Z) : Z := DslBytes.m32 (tk4 n + 1).

(** an array's grant: none when its bit denies *)
Definition gr (garb : Z -> Z -> Z) (b : bool) (t : Z) : option (N * (Z -> Z)) := if b then None else Some (Z.to_N t, garb t).
Definition ob (b : bool) (t : Z) : option N := if b then None else Some (Z.to_N t).

(** some array denied *)
Definition anyd (bit : Z -> bool) (n : Z) : bool := bit (tk1 n) || bit (tk2 n) || bit (tk3 n) || bit (tk4 n).

(** the log in replay order (ws / hs / lbs: w_size, hash_size, lit_bufsize) *)
Definition di_log (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  if bit n then [ZD n]
  else [ZA (Z.to_N n) (req_fa 1 5968); zev_of (bit (tk1 n)) (tk1 n) ws 2; zev_of (bit (tk2 n)) (tk2 n) ws 2;
        zev_of (bit (tk3 n)) (tk3 n) hs 2; zev_of (bit (tk4 n)) (tk4 n) lbs 4]
       ++ (if anyd bit n
           then ZdEndWalkU.oZF (ob (bit (tk4 n)) (tk4 n)) ++ ZdEndWalkU.oZF (ob (bit (tk3 n)) (tk3 n))
                ++ ZdEndWalkU.oZF (ob (bit (tk2 n)) (tk2 n)) ++ ZdEndWalkU.oZF (ob (bit (tk1 n)) (tk1 n)) ++ [ZF (Z.to_N n)]
           else []).

(** the state before the reset (all four granted) or before the failure tail *)
Definition di_s5 (garb : Z -> Z -> Z) (bit : Z -> bool) (cs : cstrm) (n wr wb9 ml : Z) : deflate_state :=
  s_pb (s_lbs (s_hd (s_prv (s_win (s_setup (garb n) (Z.to_N n) cs wr wb9 ml) (gr garb (bit (tk1 n)) (tk1 n)))
                       (gr garb (bit (tk2 n)) (tk2 n))) (gr garb (bit (tk3 n)) (tk3 n))) ml)
    (gr garb (bit (tk4 n)) (tk4 n)).

Definition di_res (garb : Z -> Z -> Z) (bit : Z -> bool) (cs : cstrm) (n wr wb9 ml lv st0 : Z)
    : option deflate_state * ZRet :=
  if bit n then (None, zret_of_cs cs Z_MEM_ERROR)
  else if anyd bit n then (None, zret_of_cs (ds_strm (s_fail (di_s5 garb bit cs n wr wb9 ml))) Z_MEM_ERROR)
  else let '(s, rc) := deflateReset (s_fin (di_s5 garb bit cs n wr wb9 ml) lv st0 Z_DEFLATED) in
       (Some s, zret_of_cs (ds_strm s) rc).

Lemma dinit_run : forall (garb : Z -> Z -> Z) (zc : ZCall) level wb ml st0 n sch cfg,
  di_bad level Z_DEFLATED wb ml st0 = false ->
  deflateInit2_m (hooksD req_fa garb) zc level Z_DEFLATED wb ml st0 (mkG n sch cfg [])
  = Prog.MRet (di_res garb (aef_bit sch (sched_ext cfg)) (cs_init zc) n (di_wrap wb) (di_wb9 wb) ml (di_level level) st0,
               mkG (if aef_bit sch (sched_ext cfg) n then tk1 n else tk5 n) sch cfg
                 (rev (di_log (aef_bit sch (sched_ext cfg)) n (Z.shiftl 1 (di_wb9 wb)) (Z.shiftl 1 (ml + 7))
                         (Z.shiftl 1 (ml + 6))))).
Proof.
  intros garb zc level wb ml st0 n sch cfg DB.
  unfold deflateInit2_m. rewrite DB.
  unfold dinit_body, dinit_k1, dinit_k2, dinit_k3, dinit_k4, dinit_k5, di_res, di_log, di_s5, anyd, gr, ob.
  unfold tk5, tk4, tk3, tk2, tk1.
  repeat (cbn [sbind sret zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd];
          lazymatch goal with |- context [aef_bit sch (sched_ext cfg) ?t] => destruct (aef_bit sch (sched_ext cfg) t) end).
  (* the reset's result stays abstract: never evaluate deflateReset on the symbolic state *)
  all: cbn [sbind sret zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd];
       cbv beta iota delta [orb];
       try (match goal with |- context [deflateReset ?x] => destruct (deflateReset x) end); reflexivity.
Qed.
