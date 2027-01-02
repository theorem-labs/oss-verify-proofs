(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files): the P twin of        's                        (env39 draft, md5         ), by        's                  
   (the image's modules and names);        's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ):             's ZdInitModelP.di_log / dinit_run and
   ZdInitLibP.di_rest / di_log_cons, generic in the zalloc request function [req] (fa: req_fa; zc: req_zc). The model's
   run under [hooksD req garb] is a function of the five schedule bits; only the logged request sizes depend on [req].
   The result [ZdInitModelP.di_res], the ticks and the state's fields are ZdInitModelU's own (request-free). At req_fa,
   [di_log_r req_fa] is ZdInitModelP.di_log and [zev_of_r req_fa] is ZdInitHookP.zev_of, by unfolding. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdEndWalkP ZdInitModelP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.   (* image free: oZF (qualified only), as ZdInitModelP *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section R.
  Variable req : Z -> Z -> Z.

  (** the event hooksD logs for one zalloc at tick i: a denial or a grant of [req items size] *)
  Definition zev_of_r (bit : bool) (i items size : Z) : zev := if bit then ZD i else ZA (Z.to_N i) (req items size).

  (** the log in replay order (ws / hs / lbs: w_size, hash_size, lit_bufsize) *)
  Definition di_log_r (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
    if bit n then [ZD n]
    else [ZA (Z.to_N n) (req 1 5968); zev_of_r (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n) ws 2;
          zev_of_r (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) ws 2;
          zev_of_r (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) hs 2;
          zev_of_r (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) lbs 4]
         ++ (if ZdInitModelP.anyd bit n
             then ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n))
                  ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))
                  ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n))
                  ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)]
             else []).

  (** the log after the state's event *)
  Definition di_rest_r (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
    [zev_of_r (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n) ws 2;
     zev_of_r (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) ws 2;
     zev_of_r (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) hs 2;
     zev_of_r (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) lbs 4]
    ++ (if ZdInitModelP.anyd bit n
        then ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n))
             ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))
             ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n))
             ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)]
        else []).

  Lemma di_log_cons_r : forall bit n ws hs lbs,
    di_log_r bit n ws hs lbs = zev_of_r (bit n) n 1 5968 :: (if bit n then [] else di_rest_r bit n ws hs lbs).
  Proof. intros bit n ws hs lbs. unfold di_log_r, di_rest_r. destruct (bit n); reflexivity. Qed.

  Lemma dinit_run_r : forall (garb : Z -> Z -> Z) (zc : ZCall) level wb ml st0 n sch cfg,
    di_bad level Z_DEFLATED wb ml st0 = false ->
    deflateInit2_m (hooksD req garb) zc level Z_DEFLATED wb ml st0 (mkG n sch cfg [])
    = Prog.MRet (ZdInitModelP.di_res garb (aef_bit sch (sched_ext cfg)) (cs_init zc) n (di_wrap wb) (di_wb9 wb) ml
                   (di_level level) st0,
                 mkG (if aef_bit sch (sched_ext cfg) n then ZdInitModelP.tk1 n else ZdInitModelP.tk5 n) sch cfg
                   (rev (di_log_r (aef_bit sch (sched_ext cfg)) n (Z.shiftl 1 (di_wb9 wb)) (Z.shiftl 1 (ml + 7))
                           (Z.shiftl 1 (ml + 6))))).
  Proof.
    intros garb zc level wb ml st0 n sch cfg DB.
    unfold deflateInit2_m. rewrite DB.
    unfold dinit_body, dinit_k1, dinit_k2, dinit_k3, dinit_k4, dinit_k5, ZdInitModelP.di_res, di_log_r, ZdInitModelP.di_s5,
      ZdInitModelP.anyd, ZdInitModelP.gr, ZdInitModelP.ob, zev_of_r.
    unfold ZdInitModelP.tk5, ZdInitModelP.tk4, ZdInitModelP.tk3, ZdInitModelP.tk2, ZdInitModelP.tk1.
    repeat (cbn [sbind sret zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd];
            lazymatch goal with |- context [aef_bit sch (sched_ext cfg) ?t] => destruct (aef_bit sch (sched_ext cfg) t) end).
    (* the reset's result stays abstract: never evaluate deflateReset on the symbolic state *)
    all: cbn [sbind sret zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd];
         cbv beta iota delta [orb];
         try (match goal with |- context [deflateReset ?x] => destruct (deflateReset x) end); reflexivity.
  Qed.
End R.
