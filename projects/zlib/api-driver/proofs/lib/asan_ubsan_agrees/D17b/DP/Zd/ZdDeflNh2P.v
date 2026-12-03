(*              (Part D, FG P): NH on P, in the form ZdDeflSafeG7P.SAFEG6pB_of_bse takes it, the P twin of unit-d's
   DU/Zd/ZdDeflNh2U.NH_of: unit-d's generic ZdDeflNhU.NH_core at the P block SAFE CS6pB, with F0b's csafe_ofP for the
   record-free BUSY states and ZdDeflSafeG7P.BSEP at X3 for the block entry (X3: DIGc, BUSY, nothing pending, dcore
   on the record-free copy). The conclusion is Defl6p_E8M.dsafe6ph, whose body is Defl6u_E8M.dsafe6uh's. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG7U ZdDeflInvG8U ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflNhU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSafe0bP ZdDeflSafeG7P.
Local Open Scope Z_scope.

Local Notation CS6pB := (Defl6g_M.strat_safe ZdSafe0bP.STS6pB ZdSafe0bP.FAS6pB ZdSafe0bP.SLS6pB ZdSafe0bP.HUS6pB
                                             ZdSafe0bP.RLS6pB).

Section NH2P.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Hypothesis HOCAP : OCAP < 2 ^ 31.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  Theorem NH_ofP : forall s f, DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 -> cs_next_in (ds_strm s) = 0 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    (ds_status s = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm s) = 0) ->
    Defl6h_M.rank_err s f = false ->
    ZdDeflSafeG7P.BSEP s f -> ~ Defl6x_T0.hcase s -> Defl6p_E8M.dsafe6ph CS6pB s f.
  Proof.
    intros s f Hs F IL AO AI NI W F666 RK BS NHC.
    apply (ZdDeflNhU.NH_core ws hs PBL ILEN OCAP tot0 HPBL HOCAP CS6pB s f Hs F AO AI NI W F666 RK).
    - exact (ZdSafe0bP.csafe_ofP ws hs PBL ILEN OCAP tot0 HPBL HOCAP f F).
    - intros EB G.
      assert (H4 : hdr4 (ds_status s) = false) by (rewrite EB; reflexivity).
      pose proof Hs as (D & _).
      pose proof (ZdDeflNhU.hn_get s H4) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Glb).
      pose proof (co_pbl _ _ _ _ _ _ _ D) as EPB. rewrite Glb in EPB.
      pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
      assert (Hx : DIGc (X3 s f) /\ ds_pending (X3 s f) = 0 /\ ds_pending_out (X3 s f) = 0).
      { unfold G3 in G. unfold X3, X2, X1 in G |- *.
        destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota in G |- *.
        - assert (P1 : ds_pending (set_last_flush s f) = 0) by (destruct s; exact P0).
          split; [exact H1|]. split; [exact P1|]. exact (DIGc_po0 ws hs PBL ILEN OCAP tot0 _ H1 P1).
        - specialize (G P0).
          destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P0))
            as (Hx & Hao & _ & _).
          destruct (Hao G) as (Px & Pox). split; [exact Hx|]. split; [exact Px | exact Pox]. }
      destruct Hx as (Hx & Px & Pox).
      pose proof (X3_keeps s f) as (Ks & _).
      assert (D3 : dcore ws hs PBL ILEN OCAP tot0 (set_gzhead (X3 s f) 0)).
      { pose proof Hx as (D3 & _). rewrite (hn_gz0 (X3 s f) Px ltac:(rewrite Ks, EB; reflexivity)) in D3. exact D3. }
      exact (BS ws hs PBL ILEN OCAP tot0 (X3 s f) HPBL (eq_sym EPB) IL HOCAP Hx ltac:(rewrite Ks; exact EB) Px Pox D3).
    - exact NHC.
  Qed.
End NH2P.
