(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/ZdLiftKit4A.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdLiftKit4A.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (          ; NEW): ZdLiftKit4A, the two general lemmas of DUA/Zd/ZdSetDictBrA that speak of
   D6A/DeflKitA6a.rwin (shw_subA, rwin_of_winA), word for word, apart from ZdLiftKit2A's other seven: DeflKitA6a
   sets lia's div / mod flag (`Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false)`) for
   every text that loads it, so a kit that loads it changes what lia does in the lifts that load the kit last
   (       AS/ZdbgLia*_a_p, c64 / c65: ZdGuardBadPfA's lia calls over `mod` stopped working). Only the lifts that
   use rwin (ZdResetA2, ZdInitRsA1, ZdParamsA14, ZdDeflW4KitA) load this text; they load DeflKitA6a themselves. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (*         the Ltac environment (load-time `Ltac X ::=` settings) *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(* ---- from ZdSetDictBrA ---- *)

Lemma shw_subA : forall (m : mem) P len P' len',
  P <= P' -> 0 < len' -> P' + len' <= P + len ->
  ShadowWrA.shw Segs6a.s6a_segs m P len -> ShadowWrA.shw Segs6a.s6a_segs m P' len'.
Proof.
  intros m P len P' len' HPP HL' HE H.
  unfold ShadowWrA.shw, Mem.wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

Lemma rwin_of_winA : forall (m : mem) P k n, Callee6a.asan_win m P k -> 0 < k -> 0 <= n <= k ->
  DeflKitA6a.rwin m P n.
Proof.
  intros m P k n (HA & HK & RLO & RHI & H1 & H2 & H3 & H4 & H5) Hk Hn.
  assert (P0 : 0 <= P /\ P + k + 8 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in HA; lia).
  split; [unfold amem_rng in *; lia|].
  apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia].
  destruct H1 as (qL & EL). destruct H2 as (qH & EH).
  assert (A1 : qL <= P / 64) by (apply Z.div_le_lower_bound; lia).
  assert (A2 : (P + k + 63) / 64 < qH + 1) by (apply Z.div_lt_upper_bound; lia).
  exists (64 * (P / 64)), (64 * ((P + k + 63) / 64)).
  split; [rewrite Z.mul_comm; apply Z_mod_mult|]. split; [rewrite Z.mul_comm; apply Z_mod_mult|].
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  apply (shw_subA m RLO (RHI - RLO)); [Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia
                                      | Z.div_mod_to_equations; lia | exact H5].
Qed.
