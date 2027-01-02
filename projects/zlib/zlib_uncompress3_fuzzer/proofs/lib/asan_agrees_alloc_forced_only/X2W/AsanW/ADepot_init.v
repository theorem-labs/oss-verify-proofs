(* reloc-zl14c 02a8448ba0a6543cbc05048807209cfa *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ADepot_iface OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ADepot OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ADepotKit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ADepot_tabscan OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepInit_kit.   (* [comment removed for export] *)
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS.MainExport OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS.MainFactsAsan OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.X2W.AS.MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ADepot_init () := KReplay.lz_vm "#$F;I47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/!sc24bool!sF?lis!t+$5stdpp9bitvector;definitions2bv00K!tO=N02!sD=8positive!sKI3!ty<6option!uC/5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport5mfact00C!t;~!t;+8!t;$_ok!t<z5AsanW4AImg5asegs!uL}=MainFactsAsan>!sZ$mem_fact!tEv3X2W2AS9!vj$ntry@!t@1_w!yD~!yD-p!yD~!yD4p!yD~!x47?!sZ$pure!vs%!}z25Peano2le00C!~<<lengthK!#5\?2!sEA1!tF3Logic2eq00C56Stdlib6ZArith6BinInt1Z3sub!sC=add!sC=mul!#5k=Z02C9!{4tLib8RunConst4ATOPK!~o~W5ABase7alayout01!#4+~W<ARepInit_kit2LVI!uP~!uP30K!yP;!uj~!tU+8al_nodes!t:~!t:/store!t:~!t:'4al_U!vx:x01!xO~nW6ADepot6dstate!#A83!tU%3and!#7:{!tV03dwf!t6~!t6+6dcells!t9~!t9+7d!|K%C;!#=Jv!t9%;!t9%_init7CANSEC22D!}d9!x;$1C!sA78eq_ind_r!tz~!tz85D0_!xgw!tD9=dp_!#>9$findK!#@f~!#@f11!#IQF1!#=T;!#Kl$1C4!#<Y%!#IN$4List7existsb!vb~!vb0<!vb+eqb!#=u?1!w#~!w#43!t;~!t;,4zexp04!t:~!t:31!t:~!t:32!t:~!t:33!yQ@3!#I}~!#I}':m!~j~!~j7!#Rp$1!uS~!uS,9m!}[+!uR~!uR34!t;~!t;47!#J^x4Step8rw_cells!#7:<list02I!tRx5Cells4cell00K!t1~!t1%1C!#]v?7Z_to_bv!#>\~!#>\63tf0!wFB1!v;~!v;&2!um~!um9bw!#T><2le!sB>t!{yy3Mem2wa!wR<!#bY&!vI~!vI:hw0!uiy5Frame3st!#[k~!#[k/A!sZ$!#__,1!#6K~!#6K26!ve~e9stk_merge!t4~e?stk_of_!#7a&!|6<6of_na!|:z!#3A$:!tP$_siz!uiv6Common7RunDraw:atop_range!#J@'9micromega;ZifyClasses7rew_iff!sMB5mkrel!v]34Znat5Nat2Z6inj_!#474!sH-9is_nonnegI!t:5:ZM!tE,!s`$!v5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#s7<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE5!sIE!t7F2!u,D3Op2!#R#>!v<$1!v{<8B!um&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#Xr76!#Xr$!#;$~!#;$6;!#5'%zeroK!uY@!|Y03!wpD5Psatz!xA8!s{;2!s{K6!s{N1!}oF8!sJF5!zZI3!sqF3!xS~!xS8:wr_at_sub'!#[JA2!#?t~!#?t?2!#db~!#db&4SSTF!t7~!t7+5SSPTR!uI~!uI/ST!uI~!uI,NUNIQ!uI~!uI,MAP1!#m+~!#m+'TAB!#yV<eq!#z8<8eqb_spec!#=?;7reflect!#|b3!#jL%not!#e&~!#e&-9tab_cell!#A7@1!#58H5!v3<;lt_ge_cases!#~I8or!#@I7!#8375!sOK7!uL@!#77F7!t|85False!x-:5proj2!$&,;3app!#Hgt!xI%9!xI%Kit<!#KQ&_app!#vE~!#vE+tfK!t6~!t6'!#y,&!~d~!~d,2dN!vZ~!vZ-hd!t6~!t6/!#yv~!#yv'3dlk!#8\~!#8\'dsi!$1|<6modulo!tW~!$-''AIMG_HI!#IS'!#QL'div:Z_mod_mult!#9&<mul_comm!#5/J4!sO6!#MH&3Pol!#FZG6!sk>!#N5%4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma tab_image : forall i, TAB <= i < NUNIQ ->
  seg_rom asegs (wa i) = Some (Z_to_bv 8 0) /\ forall m, m (wa i) = None -> wview asegs m (wa i) <> None.
Proof.
  intros i Hi. unfold TAB, NUNIQ in Hi.
  assert (U : bv_unsigned (wa i) = i) by (apply wa_unsigned; lia).
  assert (FS : find_segment asegs i 1 = Some TgtO_zlib_uncompress3_fuzzer_asan_segment_003).
  { rewrite a_find_segment_1 by lia.
    destruct (Z.leb_spec0 0x10000 i); destruct (Z.leb_spec0 (i + 1) 0x3b000); cbn [andb]; try lia.
    destruct (Z.leb_spec0 0x3b000 i); destruct (Z.leb_spec0 (i + 1) 0xcc000); cbn [andb]; try lia.
    destruct (Z.leb_spec0 0xcc000 i); destruct (Z.leb_spec0 (i + 1) 0xd1000); cbn [andb]; try lia.
    destruct (Z.leb_spec0 0xd1000 i); destruct (Z.leb_spec0 (i + 1) 0x67e000); cbn [andb]; try lia. reflexivity. }
  assert (OFF : Z.to_N (i - Z.of_N (seg_base TgtO_zlib_uncompress3_fuzzer_asan_segment_003)) = (0xe9858 + Z.to_N (i - 0x1ba858))%N).
  { replace (Z.of_N (seg_base TgtO_zlib_uncompress3_fuzzer_asan_segment_003)) with 0xd1000 by (vm_compute; reflexivity). lia. }
  pose proof (tab_byte_at (0xe9858 + Z.to_N (i - 0x1ba858))%N ltac:(lia)) as B.
  split.
  - unfold seg_rom, memory_read. rewrite U. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable TgtO_zlib_uncompress3_fuzzer_asan_segment_003) with true by (vm_compute; reflexivity).
    rewrite OFF. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
    rewrite B. reflexivity.
  - intros m Hm. unfold wview. rewrite Hm, U, FS.
    replace (seg_writable TgtO_zlib_uncompress3_fuzzer_asan_segment_003) with true by (vm_compute; reflexivity).
    rewrite OFF, B. discriminate.
Qed.

(* [comment removed for export] *)
Lemma tab_cell0 : forall m b, 0 <= b < 1048576 ->
  (forall i, TAB + 4 * b <= i < TAB + 4 * b + 4 -> m (wa i) = None) ->
  rw_cells asegs m (TAB + 4 * b) [C4 (Z_to_bv 64 0)].
Proof.
  intros m b Hb Hnone. unfold TAB, NUNIQ in *.
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (R : TAB <= 1812568 + 4 * b + Z.of_nat i < NUNIQ) by (unfold TAB, NUNIQ; lia).
    destruct (tab_image _ R) as [SR _].
    unfold mrd. rewrite Hnone by lia. rewrite SR.
    destruct i as [|[|[|[|i]]]]; try reflexivity. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (R : TAB <= 1812568 + 4 * b + i < NUNIQ) by (unfold TAB, NUNIQ; lia).
    destruct (tab_image _ R) as [_ WV]. apply WV. apply Hnone. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition dp_pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | _, _ => false
  end.
Lemma dp_pfact_eqb_eq : forall f g, dp_pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat (apply andb_prop in H as [H ?X]);
    repeat match goal with
    | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
    | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K
    | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
    end; subst; reflexivity.
Qed.
Lemma dp_pfact_find : forall V (l : list pfact) f,
  Forall (pfact_ok V) l -> existsb (dp_pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply dp_pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

End CANSEC1.
Local Ltac mf V m HM f H := pose proof (mfact_find asegs V m _ f HM ltac:(vm_compute; reflexivity)) as H; cbn [mfact_ok zv cellw] in H.
Local Ltac pf V HP f H := pose proof (dp_pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv] in H.

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Lemma stk_of_zero : forall m a n, 0 <= a ->
  (forall i, 0 <= i < n -> m (wa (a + i)) = Some (Z_to_bv 8 0)) -> wr_at asegs m a n -> stk asegs m a (a + n).
Proof.
  intros m a n Ha Z0 (W1 & W2 & W3). split; [lia|]. split; [lia|]. intros x Hx.
  replace x with (a + (x - a)) by lia. split; [apply W3; lia|].
  exists (Z_to_bv 8 0). unfold mrd. rewrite Z0 by lia. reflexivity.
Qed.

Lemma wr_at_sub' : forall m a n a' n', wr_at asegs m a n -> 0 <= a' -> a <= a' -> a' + n' <= a + n -> wr_at asegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

(* [comment removed for export] *)
Lemma BUD_le : forall U hs n, Forall (fun u => (length u <= 254)%nat) U -> BUD U hs n <= 255 * Z.of_nat (length U).
Proof.
  induction U as [|u U IH]; intros hs n F; cbn [BUD length]; [lia|].
  inversion F; subst. specialize (IH hs n ltac:(assumption)). unfold ucost. destruct (has_hash hs n (hashU u)); lia.
Qed.
Lemma CNT_le : forall U hs n, CNT U hs n <= Z.of_nat (length U).
Proof.
  induction U as [|u U IH]; intros hs n; cbn [CNT length]; [lia|].
  specialize (IH hs n). destruct (has_hash hs n (hashU u)); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition hw0 (w : bool) : Z := if w then 11519883094563507069 else 12622338359168852680.
Definition bw0 (w : bool) : Z := if w then 805757 else 778952.
Definition tf0 (w : bool) : Z := if w then 3 else 2.
Definition D0 (w : bool) : dstate :=
  mkD 1 (fun b => if b =? bw0 w then 1 else 0) (fun _ => hw0 w) (fun _ => 0) (fun _ => 1) (tf0 w).

Lemma bw0_bkt : forall w, bkt (hw0 w) = bw0 w.
Proof. intros [|]; reflexivity. Qed.

Lemma D0_wf : forall w U, (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U -> dwf U (D0 w).
Proof.
  intros w U LU FU. pose proof (BUD_le U (fun _ => hw0 w) 1 FU) as B1. pose proof (CNT_le U (fun _ => hw0 w) 1) as C1.
  assert (HW : 0 <= hw0 w < 2^64) by (destruct w; cbn; lia).
  assert (TF : 0 <= tf0 w <= 3) by (destruct w; cbn; lia).
  unfold dwf, D0; cbn [dN dhd dhs dlk dsid dtf].
  split; [lia|]. split. { intros i Hi. lia. }
  split. { intros b Hb. destruct (Z.eqb_spec b (bw0 w)); [| lia]. split; [lia|]. intros _. rewrite bw0_bkt. lia. }
  split. { intros i Hi. split; [exact HW|]. split; [lia|]. intros C. exfalso. exact (C eq_refl). }
  split. { intros i Hi. rewrite bw0_bkt, Z.eqb_refl. assert (i = 1) by lia. subst i. cbn. left. reflexivity. }
  change (Z.to_nat 1) with 1%nat. lia.
Qed.

Theorem adepot_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem),
  Forall (mfact_ok asegs V m) asan_mem_facts ->
  Forall (mfact_ok asegs V m) (asan_mem_facts_w w) ->
  Forall (pfact_ok V) asan_pure_facts ->
  (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->      (* [comment removed for export] *)
  ADEPOTi (mkALayout (LV V) w U) m.
Proof.
  ltac2:(KReplay.run1z (kr_t_ADepot_init ()) [] "#-\vp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000OS11pB100!s4$mS12g001MS13Q13Q11O1O1S14g001mS15g002PS16g002nS17Q!s%1g003SS18!s\%9O1S1:O1S1;O1S1<O1S1=O1S1>O1g0048Q15Q16Q1:!sV%?O1S1@!t\+4ZS1Ag005;S1Bg006hS1Cg008VS1Df3f0O3g00:>S1EO3Q1AQ1BQ1CQ1Df4f1!sB$<5S1Ff3O1!sF$g00=iS1Gg00?VS1Hf5!tU$ADS1I!sU$C<S1Jg00CVS1K!uu'f4O2g00D6S1LQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00DUS1M!$\Z$NO1S1OO1S1P!s7%QO1S1RO1S1SO1S1TO1S1UO1!s$~!s$~!s$~!s$~!s$~!s$BS1V!sKE!s$~!s$~!s$~!s$~S1WO1S1X!sPE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1YO2Q1A!%`P&!s-,JQ1KQ11f0O2Q1VO2i201upB0120f5O3g00E4S1ZQ11g00ENS1[g00EkS1\Q1\g00FHS1]g00FeS1^Q!%d+3!s%-=!t_1_!s/'`O1S1af8Q1MO1O2Q1]Q1^Q1_O1S1bf8Q1UO1O2!s?,;O1S1cf8Q1Q!s?'!tG>`!tB/d!s/'eO1S1fO2g00GCS1gp,2rcO!%dP$HgS1hg00JTS1if9O1f8f7!s@$LAS1jg00MnS1kQ11!t`$bf:Q1WO1O2S1lO2Q!vJ'NHS1mf0O1Q1lO3Q!sW/;Q1X!sW%n!sW-P4S1of!w[$n!sW&4f:!sG&4g00Q`S1pf2O1f:!t]$SHg00SbS1qQ1qg00UOS1rg00UjS1sQ1pf4O!xF&rg00WRS1tf4f0f;!sd$Y=S1u!un$f4O2O2O2i211D!xi$1g00ZiS1vf<O1g00\\S1wQ!s{%3O1Q!s?%!t$$Q1tf3!s7&f:O3Q!s{'3O2!v~$]7S1xQ14f;Q14Q1sf0Q1vf=O1O2i221l!t?$!sO$Uf<f;f6f5O4!t7&f0O6g00_KS1yf=Q1Ig00aAS1zQ1W!xd%g00bnS1{Q!s%3!xl%{Q!%k?&|O1S1}O!{|2~O1S20!yW@!sx/{!s%d!t\%2!tS/22!td223O1S24!s2%5O1S26!sB,7O1S28!sX1!sb/9O3S2:f7!yV$2g00cSS2;O2S2<!y_$2g00d3S2=Q1Gg00dOS2>Q2:O1Q1IO3Q2;O3dO5Q1Hf=Q2!z<$yf>Q1IQ1zQ1XQ!vKB!s%'!tp??O3S2@f8Q!t`'Q!t[$Q2>Q2@!tV6!s=$!tV$?!tV'M!tSH!tb34!tb;!s$,!s~$!x,=!wD%A!s`63S2Bf9!uI7B!uI6?Q2B!uI%@!uI'Qg00fDS2CQ1^Q22O1S2DO3S2Ef:!s|7E!s|6@Q2E!s|%A!s|'UQ!sw&!tr&Ff;!st7F!st6AQ2F!st%B!}/%fbS2Gg00hOS2Hg00j;S2IQ1bO1S2Jg00kgS2K!#5a&2L!vi$dO1S2Mg00mSS2NQ2NQ2HQ2IQ1aO1Q2K!#8A&2HQ2J!s6$!#8:&2Ig00o?S2OQ1eO1S2P!s}%Q!xhW!s%9{!t$$!s$SS2RO4S2Sf<!vg7S!vg6BQ2S!vg%CQ1IQ2G!ue-!#8U$2TQ1fQ2QQ!t&%Uf=!t&7U!t&6CQ2U!t&%D!t&'LQ2MQ!sx$O4S2Vf>!sr7V!sr6DQ2VO2Q1wQ1tf;Q1vfDO1fB!#7y,;O2S2Wg00o]S2XQ1DfEfBQ1Eg011MS2Y!xH$^!w%1!#67'!wA2!s+5|O1S2Z!w<;[O1S2\!s:1]O1Q1SQ2TO3S2^fA!u`1Bg013:S2_Q2^O1Q1E!ue+7!%{Z%EfBQ2^O4Q!uC%FfCQ1EQ!u>]{!s217!#8='`O1S2a!uQ9!sH%b!s73cO1Q1P!tX'!sn&dO3S2efB!u_2Q2_Q2e!uZ9FfCQ2e!uZ+GfD!uZ=!s+$!tY5f!w,&LO3S2gfC!tL7g!tL9GfDQ2g!tL+HfE!tL'N!zh$!tR+}O1S2hO1S2iO1S2jO2!ut&2C!#4h$kfD!tF7k!tF9HfEQ2k!tF+IfF!tF:7Q!#<z&S2l!#@a$PQ!w-%mfE!t@7m!t@9IfFQ2m!t@+JfG!|#%4iS2n!tE1<O1S2o!t;%!#4{3!#>;$p!wF/qO2S2rfF!t\7r!t\9JfGQ2r!t\+KfH!t\%6VS2s!#3&$O2S2tfG!s{7t!s{9KfHQ2t!s{+LfI!vs$s!#3t%2S2ufH!sv7u!sv9LfIQ2u!sv+MfJ!wk-T!vL':O1S2v!vL%S!zt4!}Y2!}\2!s5+9O1S2w!vm%x!{F1!s$1S2y!z-%zfI!uA7z!uA9MfJQ2zO4Q12!&0D/OfLO3Q1Ff0!&0?$hQ1ifPO1f1fNO3Q1j!t/$1Q!#JH&]Q1bfQ!#<3%O3!sD'!#J5%!sD$R!#9+'{!sG&4Q!#J5%QO3Q1rg018CS2|Q1DfQ!~B6!#6D2}g019gS2~g01:GS30g01;jS31g01=MS32Q1>g01>3S33f5!tI$34O1g01?gS35Q3!uR$S36O4Q1rQ!tG8!tM'2[!tB$37!tO-38Q2~Q!tE$@GS39Q34O1Q!t#+!s|2\!#7@Y!#9P:!s$1S3:!#Pu&9O1S3;g01AjS3<!uo%O2!ty%Q39Q!v6$!#7C'2S3=!u+/S3>!u/%11!wY%C^S3?!u23!u~1@f0O2S3Ag01D:S3Bf0Q1\Q!t`%3;Q3<f6!tS%S3C!#RV$ZQ1@fSg01DVS3Df!sn$g01F3S3EQ1?O1S3FO3S3G!&8O$i231ipB1123!ti+Q3?!t4$CQ3;O2f0O2Q!tH$2cO2S3HO2Q!sd'!s_,!wS/!zR$T!zp&Q1c!vA,1Q!yQ'FUS3I!v`&!xH=!sp'!{D%3J!sn2!|i$1f5!vb'!#;Y$3K!wI'i241wn0112400020000!t=3g01HIS3L!u4+3J!u$%!s1&fO2O!#Rj%!s$'i252EU!uq$5i262ES!s2$6i272EN!s2$7i281LpB2128i293HMW!s>$9fM!~j0NfKO3S3MQ1FQ2;!~n-OO1Q2;fM!~o<P!~o+S3N!~r7Q!vT&O3S3O!~r1PO3S3P!#6a%SfPg01IiS3Q!#>A%2}O1S3R!#6Y,!#Q['3SO1S3TO3S3Uf4!#5c53UO1Q3Q!#5c3SfPQ3U!#7~'TfQQ!t>+38O1S3VQ1PQ!t%%Wf5!t%7W!t%9!sr$W!t%+UfR!t%,!|j,{!#8Q3!#304!sJ12wO1S3!$YQ=S3Y!s51Z!#B~%dO3S3[f6!u;7[!u;9!u+$[!u;+VfSQ3Qg01KcS3\Q3@Q3ZO2S3]f7!s{7]!s{9!sl$]!s{+WfTQ3QQ3\!#7-3{Q!uA3^!~K&_!#TB2!t?%_!t?9!t0$_!t?+XfU!wQ'!#@z'cO1S3`O2S3a!yw1!wF+!#G[7!x&5!sV;!sA2!s22!#8X4!xx5!t[5!t:43!$_X~!$_X?S3b!#9B$c!#VY2!w`%c!w`9!wQ$c!w`+YfV!w`'T!wM&3KO1S3!zy$e!#V^2!t%%e!t%9!sr$!#Jl+ZfW!xc-TQ!x[%f!#C/9{!s27!w%$2xO1S3g!v$?h!v$%i!#Wg2!t}%i!t}9!tn$i!t}+[fX!t}$n!#E8&j!#HQ2!te$25!tI1jO2S3k!#UG2!tG%k!tG9!t8$kO4Q1w!#;#%YQ2}!#:p23SO2S3l!#;Z:YQ!#AQ&Q39Q!sN3S3m!sQ0ZQ3>O4S3n!#=q,A!#=b$3Z!#>m,[Q!#>h&Q!#>[$o!#=u-S3p!#>Y/3^!#>Q$HO2Q!sP3q!tN/!#>J'\!#>J=Q3b!#=&2S3r!sm0!sj'!#>D%s!sh4KO2S3t!#BJ0uO4S3vQ!#=p$!tZ$3s!tN$S3w!s4'fO2S3xO4S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2f8Q1wQ3mQ3~f7!s1$nQ3}f6!s1$pQ3|f5!s1$qQ3{f!xM$3rQ3zf3!s1$vQ3yf2g01MPS40!w_&!tP'2iO2S41Q3xg01O6S42!sG+!uZ3h!vD1S43f1O5!uV+!sy&wg01PbS44g01QBS45Q43!zr$2O4g01RiS46!#o?%!#Co&!#MQ7!s%V{!s%9!#Qn-!s$YS47Q!#qE+2!u'$!s5'!u5l!#f@7!s$A2S48O2S49g01TUS4:!#v8&!&Wx%\O2S4;Q1Y!u&%44Q4;O1S4<Q1bO2S4=g01U<S4>Q10!|l$JQ44Q3?g01UaS4?Q4;Q4<!#s+%4<O2Q1YQ1b!#s=&!sj$@O<fWO4S4AQ!sv$VCS4B!tS/]O2S4CO1S4DQ3?Q2C!tV$C!u5%EQ11Q35g01VhS4FO1Q13Q4FO1g01WTS4GQ11f!sP$Hg01X2S4I!s|$g01XPS4Jg01Y4S4K!s;'Y_S4Lg01Z>S4MQ4Mg01Z^S4Ng01[>S4OQ11g01[iS4P!s1%\LS4Q!s1&oS4R!uO,Sg01]RS4T!s9$!w-$UO3S4VQ!sL%2iO2O3S4Wg01^5S4XQ!sz$!s+'!sM'!~O$4YO3S4Z!s`'vO2S4[!#Is%^\S4\O7g01_<Q!u@&Q4NO2S4]g01_^f0f2!#84'g01`Pf0f2O2!#8+$g01a<!s|$Cf!#4j$4^i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=!u'$!#ID$!#6<&0O2S4_!#32%`!s>$\Q4_!uR&a!uG$O3pB112=f0faQ1XO1S4bO1S4ci2>7__arith!t=$>i2?4cstr!s4$?i2@3LU0!s3$@i2A1H!s1$A!tR3]!#6|&4d!tW&e!tW'd!tW&fQ44Q1SO1S4g!#WO$x!si'!sl'^!sl+h!s[&iQ4gO2!zE$LQ1Df!sS-_!u>&jO2S4k!sV&lf0O4i2B1z!vM$Bf!t/$4h!tc&mf0O6!sq&[Q4iQ4mO4f0i2C1K!uO$C!uU%!s2%Q!#5b+49Q!}v4[O2S4n!}v0nO1S4o!za&pQ!}q4Q4?Q4nQ4o!}l'o!}l+!}a$VO4S4qQ4pQ4B!~l&r!}M'<O2S4s!}H%Q!}C/Q4HQ!}/&Q4J!zc,LQ!|s$Q4NQ!|i$!{b'W!{O&3j!|1%tQ!|+,!{~+fO2S4uO3S4vO4Q4\O7Q4]Q4^!zs%!zg%!z^%!zV64`!t'$S4w!zI'!su$x!zD-`!x+&yO1S4z!z9%!z1%!z&%!y}34!t~%Q3xO3g01a[S4{!sA'e!sA%!y;+[Q!xW$4!xq%g01b7S4|fZ!sP%!xD2AQ4=Q4DQ4Ep-!wr$2~Q4Fg01d3S4}g01d_S4~!t9$MO2S50g01eHS51g01f4S5!tF$50Q!sJ&NO2S53!tr$f]S54O2S55O2!wz'O3S56!x#6g01gIS57!x+7g01gmS58!xH9!x_@!#5#$0O2g01hQS59Q4U!x=&g01i8S5:!se7f3O6O7S5;Q3EQ4M!ynD!t5%CO2S5<Q59Q4W!t3&O8!yLAi2D4__p!#52$D!wG&!#?^$20f0O2f1O2S5=!{j&!~Z+!s<$>!#83$2!#E8,=!s+$Df0!|z$bQ2?O2Q4bfRO3!yy;S5?f1g01i\S5@fZQ4dQ1f!y@%f@Q5?!yE<Q!}@_V!vE0!|iE3?Q4_Q4`!ud$12=Q4c!|B<!u#xt!u#$v!u#PwQ4x!u#FO9O6!#8x&fO2f0O6!u@8!#5n$rQ!#5[C!|9XZ!wX2!sS@W!v+0!#5rG!{;$4a!x2$!s1$`!v<$!v>,!#5[;O8O4!s$/i2E2F9!sB$Ei2F2F8!s2$Fi2G2F7!s2$Gi2H2F!ve%Hi2I2F5!s2$Ii2J2F4!s2$Ji2K2F!{~%Ki2L2F2!s2$Li2M2F1!s2$M!#M~+P!#QC63!#bt$2S5A!#KC/5B!#QK-P!#QK/!sQ3C!sQ1!#i50!t-&O2S5DQ!#j>/!#Q`'5D!sF%E!#Qc%R!#Qc15F!#hZ21!#i;,5D!#i;,HO2S5GQ!sX5!tk-!#4/$S!#Qh-S5H!v84I!u0'!ub0I!ub2!sr'!#A+$5JQ3uO4!#:d%!t<$5!#h<+5!#h<&S5K!#h?0e!y}$5!s+$6!s+$!xt%8!s2$9!#gx%3MQ1Fg01kWS5L!#gq15L!#gq&3NQ3OQ!#f|1l7S5MQ2YQ!#ft$3dO3S5N!#f_75NO1Q5M!#f_75N!#f_/!sy&!#fW$!sy$O!#fW75O!sy9!sj$O!#fW/!sy%!$&i8!#`917!s23!#\:?5P!s1,Q!#fE,5R!#fE75R!u%9!tr$R!#fE/5MQ!#f@$5QO2S5S!#f@75S!sv9!sg$S!#f@/!sv%!#iO-!u2/T!#f6$5U!#f675U!t59!s~$U!#f6/!x'&a!#`F6!v|5{!wT:!sD57!s;1{!sz:{!s2:7!sM:!sh8!s8$2`O1!s$~!s$BS5V!~x%W!#f,75W!wW9!wH$W!#f,/!{a&!#f,$!zY$X!#e}75X!sy9!sj$X!#e}/5MQ2nQ3f!#Y;2!$DJ+O1S5YO2S5Z!#e:75Z!t:9!t'$Z!#cq-XQ2}!#5S$!#5u'X!#cQ0t!#a:15[!sQ/5Q!#cQ$5\!#8o5Q!#cQ,Z!#8l2]!#c#/5^!#8o/5T!#cQ+!sP3_!tN/!#8g'[!#8g0`!#8g25V!#cT35a!sp0!sm'!#8b%b!sh-!#~m05cO4S5d!#8}%!tR$5b!tF&e!s4'fO2S5fO4S5gO2S5hO2S5iO2S5jO2S5kO2S5lO2!#c>$5[Q5l!#c>$5\Q5k!#c>$5^Q5j!#c>$5_Q5i!#c>$5aQ5hf2!s1$dQ5gf1!#S4AZO2S5m!#S4-5mO1S5n!#S4$5o!#S485mQ5n!#S4%5n!#S40UO4Q5oQ4BQ4nO1!#S-&o!#Oq%!#S'`!#[T&5YO2O3S5pQ4XQ!#RjWa!sj$S5qQ!#R_-Q4jO!#BB$!#RU?5e!sd$Q5fO3Q!#RP'3w!s<%!#RP'ZQ4f!#RP+Q4|!#fp$5Y!#Gi;!#N&%!#QC7Q!#Q>8Q!#OvJ!#Ok%Z!#OkI!#Oc/!#OR-5>!{4$!#OH=y!#OH%yfQ!#OH>rf1Q5@fY!#lC$!v8%f?Q5r!#K$Z!#OCFZ!#OCRa!#J&E!u#x5p!#OCT!{5%!#L'E9O6Q3x!#O;+!#L:0!s:$E!s+$G!s+$!#b>$I!s+$J!s+$!#`#$!$/S$!#KVD5L!#65$s!#6%0t!#KV=!sQ2u!#KV?!t-%O2S5v!#KV:v!sF%wQ!#K@Av!#K@2x!#K@=!#K%7!t[&!u50y!u515JQ5cO4Q!#JRQi2N1bn0112N01020101fIfCfBfA!t-/K!wK8fM!wJ%z!#;/0!s]/!wG0!sN>!$:'1!t#$O2!w@:!sS2N!wp'{!#>>,M!#>>2|!wj@{!wj1Q!sU5!tx-!#=Q$N!#zk?I!u:&!uh=!sk'!#>>%!v~4!$:2$MQ!$9}+!$9x@!#8q%!tp$5}!#P]+}!$9s7!tY,L!xJ9!vt$S5~!u8;L!xJ1!sN>5{!x6IO!x6&60!x6-N!x6261!x6?60!x62!sU5!td'!x6+O!x6BN!x6?L!sk,!x6%62!x69N!x6S!tp$62!x6+62!x66Q1tfFQ1vfOO1fMO3f0!tf&N!xC9P!uB?O!#HW0!sZ'Q!sZA!x32Q!}pOR!x`'3!x`-Q!x`34!x`@3!x`34!x`9O!x`,R!x`B!uhB2{!xQ9Q!xQS!ta$2{!xQ+2{!xQ8!#83+!wf8R!t|?P!v?$!wRGS!wR'5!tD$!#:r@65!#6-2!#:oO!u&C5!$Ho9R!w$M!#;N-Q1tfJQ1vfS!$R#$!|4+R!vp9T!tl?S!vW3U!{XOV!w+'6!{X-U!{X37!wB@6!{X37!wB9S!{X,V!{XBU!uhB!sk'!#5:%8!we9U!{gS!tp$68!#5:+8!{g4!tU,T!up$!w'GW!w''9!w'-V!w'3:!w'@9!w'3:!w'9T!w',W!w'BV!w'?T!sk,!w'&;!w'9V!w'S!tp$6;!w',;!w'2Q1tfNQ1vfWO1fU!|,-V!vw3X!{QOZ!wL'<!wL-Y!wL3=!wL@<!wL3=!wL9W!wL,Z!wLBY!wL?W!sk,!wL&>!wL9Y!wLS!tp$6>!wL,>!wL4!vnB[!vn'?!sU$!#]=0!vX4?!#7G2]!vX9XQ!#]R43I!x'&!vD:XQ!#]D/!v5-Z!#7GMg!z<,RQ1vf[O1fY!z<$!u}@]!u}%!yj-\!yj1!v5?!sr2^!{6'!vI0!s|%]!s|A!v$%[Q!$4B-!z6@]!vp?[Q4h!vp9]!z#S[Q4iQ!$4z$!yw/!v$B_!v$>^!v$G!$6o0!v$@^!v$?\Q4k!v$9^!v$S\Q4l!v$$k!v$-Q1tfVQ1vf_O1f]!z,/!v57a!v5>`!v5G_!v5,b!v5Ba!v5?_!sk,!#4G%@!vD9a!vDS!tp$6@!#4G+@!vL0!tO'`!u?,c!u?Bb!u??`!sk,!u?&A!u?9b!u?S!tp$6A!u?,A!u?+Q1tfZQ1vfcO1fa!#;$,b!uL,e!uLBd!uL?c!sk&f!uL+B!uL9e!uLSc!uA$B!uL,B!uL-!tM'd!tM&g!tM+C!tM9f!tMSd!tB$C!tM,C!tM&Q1tf^Q1vfgO1fe!vq-f!tZ&i!tZ&!tW9h!tWSg!wp,j!u\+D!tf,D!tf+!$D\$!sP$k!xB&S6E!~D&!tr%ig01n1S6F!xV43fk!sW%G!tT1S6H!se1oZS6I!uR4o!{cAig021DS6!#LM'9Q!t75K!sV12mS6L!#uK$6M!sA14WS6N!tR2f!v_2S6O!#C2/?Q2Cf!$q@+M!#?9$P!s|&kQ1\g026@S6Q!#5\$f!#?[%R!u%,!x6-g027hS6Sf1Q3<fm!|N%!xD%Q2Cn010!s#$!xG8!#6/,NS6T!tr0!sj&f0O2S6UQ3?f0!s:'!t]%V!u#-f!%HM$cf!x#$W!}t8m!w]&!u;22CO2O1S6XQ3>O3S6YO3S6ZO!#VA3!zB%iQ1\f0!t;%!zM$!u`&!th0[!zO$!vz&S6\!{$+i!y5&!s`$!s0&!#`#5O2!#r;%!{/2!{Y&]!vC&!zN0Q6IQ!xV'!yV%!yA0Q!y<4!s}&l!|-+^!zs7!w[+!w50!sb&n!sb+_Q!w;$!vVAQ6^Q6[O2S6!#7N$^!v>&a!v>,f0!v~&fO2S6b!v7=!$#3&h!#]{8j!te%c!{m1d!}?/hQ2]!s`36]!|H3eO4S6f!s\/!#V,-!t/3gO4S6h!t20c!}n&i!s<0f!tH4E!tH3jO4S6k!wD'!}T'jQ!}=:Q!}8'l!uq%l!};Zm!x^3j!x^,m!x^+nQ!|s:l!|s&6Y!t%23S6o!x},h!xo$EQ!|9&Q6E!xz&pO4S6q!sL+6]!sD$]!y#&rO4S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2fIQ1wQ6fQ6yfU!s1$hQ6xfE!s1$iQ6wfT!s1$kQ6vfS!s1$mQ6u!w-%g028E!vh-g028gS6z!#}>$!s?,3Q6lO2Q6Sf2!#5N,2Q!sP+3Q3<fn!sP$!vg%n!uA$!#6R&!#_I$!x87f1!x%Lf!$#c%f4Q3<fo!yO%{!#3=%3<fpO1!yT0pQ6R!zN$i2O2Hb!w_$O!|a$NQ!#8h&!s^&O2Q3B!sj'!#8r$fH!sQ$Of5f0f4O7i2P1!#sb$Pf0O1g029JS6|Q6{!s3%cfnf5f4!#H'/!#H$&f6O2S6}O2S6~!#:&+1\Q6~Q3;!~J%!v,$!%$p,tfq!%4\4uO1f1fs!%$k;v!zr&!%4\8w!#6S%!%4Y2v!w|+vQ2}Q36O4!s6&w!#af8!%/a$!#6=0!sW%xQ!#Jo17!#8u$!#Y8%!#RF>9!sP%O!#RF+{!#Y2170!#6m0!#L5<:O!#L5<|!#L5=!u;%{!~c,~!#GKA:!v$<|!sh%p+01@!#DH?;!#DHL6|!{h&DQ3<f<!s<$1!{20=!{2-=!{2+i2Q2NE!uZ$Qi2R3CS!ug%Ri2S4CN16!s4$Si2T3IM!$%1$Ti2U3IM1!s3$Ui2V3CBK!s3$Vi2W3CST!s3$Wi2X3CTF!s3$X!s+$5!s+$!sy%!#|i'1129fr!{G0sfpO3S71!%193t!%19$r!{L<u!{L+S72!{O7v!{O+S7!{R2uO3S7!wj'uQ2}Q5B!wz+vQ38Q5C!{e-!$Ms'1Q!$M^'z!zU35!zU35GQ!zj2!sv%z!yo,}!yo/S76Q5I!tE+{!z;,!#A;$77!$>A$!xn+C!$Oh'3O!$9VA!z?$O2S78!$9Y-78O1S79!$9Y$7:!$9Y878Q79!$9Y%79O!$9Y/zO4S7;Q7:Q!$pE/p+01AO2S7<O1S7!$4a&44Q7<!u@%>Q!$1C1g02;US7?!$1:%!$WP]!$6\%!$e}$!%/BQ2h!$C<$!s$=S7!vd$A!$XVG7Ag02<3S7B!$a:&MO2S7C!$XfC!~',7@!~#%7@!#:/&!$n'$!$;\7!~`,!$Sd%!~a%!s3$!se&!#:Z$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!$SBB!}u%!$S=/t!$S=$!}u&72Q73Q!}$2t!}$2u!}$/v!}$,wQ!|j6x!|j;76Q5y!|S-77!$2@$!|D1!tz%!|D3!{1%7=Q!z_5Q!zZw!$O:1!zT8!z{-!%WV>!z_,DO2S7E!z_IEQ7BQ!zOQD!zO&D!zOQ!$72$!zO&5L!zO{n0!$7:/nfhfgfffQfMfIfEfAf=f9f2O<!#;u/r!#;u,r!th+g02<Zf8Q3<fsO!#G<$=?S7FQ3B!s<-Q3?!s2&f8O2O2Q!sG%9Q3<ft!sG-tO1f9!#?d'sQ3Df4O!#93&f0Q3Bf:Q3<fuO1O2fIf5!$JNAvO2S7G!#7s/GO1S7H!#7s%I!#7s9GQ7H!#7s&H!#7s0qO4S7JQ7I!#7s0fwO2S7KO1S7L!#7p,K!#7p$M!$nT&!s%$2~Q4FQ51Q5!#Xu%=YS7N!s1%>BS7!z4$3;O2S7P!$rq&PO2S7QO3!sZ%Q53Q50O3O3Q54!#Ac$!sx-!sZ'OO2S7R!s:&!t/$Q!sw,L!%i:%S7SO!ss1!$sl'O3!#9o,>kS7T!t'$GQ11f2O2S7Uf1Q!s;%!~V&f3Q!sK/3O2f3!sB'!$C2$S7V!$J@B!$G>@!t,$2aO2S7WQ7B!s7&1!%Mo%2S7X!~3'!$K,&!$KO:!$lOV!$O>$!${@$:O2S7YQ4Q!s:-!w{$ZQ7WO3O3S7[Q!$v+-!t&BU!uE$!t0$7[Q7ZO3S7\!#3{+!uEv!#6h$7!$nn'!$wo95O6S7]!tQ/!$y=[3@O2!v2[!w1'7ZQ7XO3O3!v:+O8O8!$xtDY4__x!#[n$Yi2Z4__x3!s4$Z!s+$D!}Z03Bf2f1!#jf$!#QW13O!{c$^!sE$3!%+L%7^!xk&_!#NS$!#d|&4O2f5!s7+3@f3!s[%3!sy04!sy%`O!$Q^-!s+/!$Qj&Y!s+$Z!s+$D!#5g$?Q2MO2f?Q3<fzO1f9f4f8f>O7!#9h4i2[2H!#:$$[!#^p%Af0O1!#6|%uO1f:O2fE!#6V2!#5F$7LQ!#4w74}!#3i&RQ50O3Q55!#4A47Q!#46253!#3~DQ!#34bU!{G1!|Rv!~B%!#3|+!sSAXQ7BQ!~4Mg02?I!tbVWQ4X!|r,O6!uoZ7]!t6D!#AP1!#3$_!%;b,!~K/4U!y%$7ZO3!w1T!#Jp%cO2!#331!$\>GY!~}=?!%<O%!~6%7^!s3$3Bf2Q!~`'!#_e$f2O3g02?m!~%%Q1rf6Q3Bf5!#Av%!#3f+7`!#Yy$5!so%5!u+%!~m9!~sB?Q2Cf?O2f?!#BA$zO1!~s$:f>O8!#E_9!~o0n20!#b='11000!s'$i2\1o!sS$\i2]2BW!s2$]i2^2Hi!sc$^!s+$!#\]06QQ6}O2S7a!#`]/7a!#`],ZQ1@fp!#\[<e!$bt%Qf0O1i2_1ri2`1nn10212N12_!tw%12P1112`i2a2b!#5>$a!s+$_!sd$!#cW'wQ6oQ6tQ!#iD$!#Dq@lO2S7b!#Dq/bO1S7c!#Dq%d!#Dq9bQ7c!#Dq&c!#Dq0gO4S7eQ7d!#Dq1mO2S7fO1S7g!#Dq,f!#@e$hQ!%--A!#@tm!#N9'!#B1%i!#=IP59Q7i!~r5!s]C4X!s]-8!$awD6V!|s&!tz,3S7j!|,/f0f5f4O2!{Z:AQ7j!#vI&!#wU&!#oG,m!#\q+pQ1WO1S7kO2S7l!#oJ:oO1O2O1S7m!#oM+!{{-!#z\-!v}/nQ7nO2g02@JS7o!tK&l!tK,o!tK&pO2S7qQ!#yY%!sf,rO2S7sg02@eS7tQ30!ti6nO!#eS1S7u!ts&Q!#t-'!ug$7lQ!sx%v!sm&7m!s\/w!#V4'!sT%vQ44Q45Q7wO1O1O2Q6YO4!#4e&!t%,lQ7sQ7uO4S7x!uX/7s!sf'u!sf-S7yO2!t5+7vQ!uM%7w!#sE/g02ABS7z!t--Q6YO5Q1wQ7xQ7yf9Q!vn17sQ4gO2S7{Q!vG/6X!uX/|!#~-$7}!v95v!se&~Q7|!u~2~!u>'|O1O1S80O!#l7$!v%8{!sf$S81!tk0{Q!s\-S8!uw-~Q7}!ul'Q!ug+{Q!tz%!ug$!sr444Q1PO1S83O2S84!#[p$!#5B@nO2S85!#5B-85O1S86!#5B$87!#5B885Q86!#5B%86!#5B0iO4S88Q87!#5B1oO2S89O1S8:!#5B+89!{7$8;Q!$pH^WQ!%So5!#Nc$YQ7iO3O3Q4[O3S8<!#5$'!$w0H!%R7-7rO2!%TU$8=!%Jq,s!#hz$1S8>!#3{;!#kL%\Q7qQ2iO2Q7{!$w?-7l!s<%1!x@'nf0!yF$!t]$BfWQ7~!%@-:!w1%8:Q!vbb!%NG02lO2O3!vu,8<Q7Z!#N>'!$zfN_!sr$Q1\Q8=!#>>$!vY&Q!vNKlO2Q84!vN3l!vN33>!vN+V!}V&83O!%C^,O4Q82eO4Q7ye!$sK$012^f2f0f1!#MR%A!#@b0wQ6qQ6s!|RBjO2S8?!|R0?O1S8@!|R&A!|R:?Q8@!|R'@!|R1eO4S8BQ8A!|R2kO2S8CO1S8!%^u,!s7%EO2S8F!xqf!xw2oO2O3S8G!s6'q!s6%H!%Tl/7CO3S8I!y5U!y8&!~z$J!t'$S8K!s<'MO2S8L!%%3,7p!%%3F!$+r%oO2!sw$Q6p!yR/!$34%!t@$M!sG%!%%F'j!sD$n!$3`$8N!%%Q-!xp58C!xa+8E!xY&O!xY:C!sI$!xY%E!xY1fO4S8PQ8OQ4B!#E?$8Q!xJ&7cO2S8R!xB_8G!%Y\0!#5k&!#N2%i!#5t%!~8T8J!wk&6[!%`t-Q7k!whD8MQ6`!wX/6n!wU&S!wP,k!#JQ$1\Q6_!x9,!%-$-jQ8SQ2q!#W]1eQ7dQ7gQ7h!%-$~!%-$$8G!#F9I!s+$!%-$9!|n$!%-$:fq!#D6$8TQ29O2Q8Tfc!%-/=8UfRQ5@fj!vq$M!v?%fQQ8U!vD<!yr_!%-/$!u|+!%-/J8J!%+-&f0Q8TO1S8V!yI<!u-w8H!u-$I!u-O8KQ8L!%-6'!u#=O9O6Q8N!#=C,6a!#=P-0Q!$:&0!#?5$WQ6rQ!%vc$!sB$!$/07j!$/0IS8X!%w%,!t:-!#F+$8X!#HD$!#DI2!#42$8QQ!#3w`!#3q+[O3S8YQ4XQ8Y!#>vX!v:$ZQ8Z!#BL,p!$'|$1S8[!yK<!#8X+!$Em&!$+W$8\!sz&!v0$8\Q!%m$3!$@%&!sV&^!%lu1kQ!$F''!sH&_!#8r+!#g<$8^!t2&`!%lb,jQ8^Q8`O4!#xc%!%l]1!y'&8!$fS$]!$5d$!y$-8W!y$32y!xb3afM!xb-!sq%8W!xb'a!xb~!%@D$!#DW'Y!xh$!#H5Ra!t~$Z!%s;/Q!xQG8\!$Tc'8]!x?48`!x05\Q8!yr%!x%61cO2S8b!x%1`Q8b!x%9f0!vn2BQ8AQ8DQ!#BgC!#ZCV8Y!%=w1!wZB!%abX8ZQ4a!#FH%a!%ab/f0fo!}4+!%e,<8!v2~!v24!#9z%Y!v2H!v_&!%dnU_Q8Z!#Cq%Z!%dn0!v#?!%?Z0!$P?06FQ!$PR26IQ6e!s92JQ6g!s92L!$v-'!s9+NQ6jO4Q6vO!$R;'eQ1ofaO1f_O6Q1m!s1$`O6!tQ2!#3]0g02C1g02DYS8d!#^^-!$O|'0Q3<!$]i$!$Jv;!vZ$N!xY$IfkO1pB0000Q11Q2C!s2,!sd&!s7%S8e!$So&6S8!#d+$8g!$B|1!vG1!#;h2o!$if@!vh$!$H8'!t&@L!$H`1g02FFS8hQ8fO1S8i!t3@!$Xg4m!tg;!$T8Ag02GmQ!wM?m!wMMm!wM8!w<%l!w<%j!$`$$!tv1!#Em,NQ!$_7'!$_$&8h!tn@l!tnMl!tn>kO1O!&Uc%!vL+1\Q1mfcO1!#em6g02IUQ!uG-!vw4K=!sE@LeQ!v,83!v12!$]%,h!ta&aO1!#f'&\Q8i!#f1+!#o[$!sJ+2MO2!$]@'h!z}&!sF$!s0&!$`X7eQ1tfaQ1vfjO1fhO3ei2b5SKS1!$7X$b!s+$Rf1f0O2n211!w7&12!s/&!sF$!#X2$S!sLHT!sLHU!sLHV!sLHW!sLHX!sL=i2c2WFpB212ci2d3CS!#uV$di2e2WS!s2$ei2f2WN!s2$fi2g2Z!s2%gi2h4CN2!sX%hi2i4CN2!%P<$ii2j4CMAP!s4$ji2k3CNU!s3$ki2l4CPTR!s4$l!$eA/E!#O$%kO2S8l!|P&1Z!$7a$NNS8mf0Q1bO2Q2CO3S8n!sF+Q8mQ1of<O1!sF,!z0$?g02NnS8of0O2S8p!s;%Q6\!&?5/!#=d%o!sj&O!#yn,!s|'fO2S8q!s\07F!sq'!s\'3?Q8qf0!zJ3!wM$B!ua3XO1S8rO2S8s!ua/!uA$!sJ$F!$a,&8t!uL1!uo%!u$%8t!t|/8t!#[P%u!uV3!uq,b!u;68u!#yt$!sE$8t!u7;w!tq,8l!wP/v!u508s!sB/wQ!#r9+7!s%F~O!$E,9O1S8xQ8lO2S8y!uj-l!uj&z!uO/S8{!vC'xQ8sO2S8|!sZ-!&Ip%8}!sZ1~!v-'z!sZ$!s1$}!tA$O2S90O2S91O2S9!s5$3O2S94O2!xG,8k!uo%11Q8n!vS%S95g02PYS96!sE+8lg02Q9S97Q1bQ8kO2O6Q1wQ8wQ9!$vD,8r!sU%95Q96!s4+8sQ!s^&r!s^+yQ93!#Dx/!#Zo~!#cb$8x!$9a%V!#ZwOS98!#Zz/8xQ5>!#Zr6S99!#Zu$G!~s%9:!#Zu$9:f9!#Zu/A!ux${Q92!ux3!s%%!vk$!s%1!$CV8TO2S9;!s:1RO2S9<!$6Z0!u{$1cO2S9=Q7QO3S9>!sH7bO2S9?Q7RO3g02Q[!#4u$RD!tP$O!#;2%Q7SO3S9@O3O3S9A!$7U'S9B!tu&!s/+!$8W+SQ50O3S9C!$8O,!tH$9=!s@&D!s=&!uF3SO2S9E!sT,!s=&QO2S9FO3S9GO3S9H!tU+O2S9I!tW'I!vW3!t++9F!s/'!v$19?!$9~$!uV%O!$Gw14}Q!u9/!u',<Q9G!tQ-!v#39BQ!$:k,S9J!t''O!$:z/!$G`$!$GV,4O2f2!s2&6O2O4f!sF15!$Gv2S9K!$+o|47!|O%!$6o+!$DN98O6O7S9L!$:kDReS9M!#S2UI!~#$!#ie$S!$Ii&|O2S9NO3S9O!#SKHP!x&$OQ4uO3S9P!~{1!$>[C!u/W!t3&!#qA-!$JL,1aO2!uC'!&n|%2O3!u^49O2!y]%Q!#ql&PO2O3S9R!umOR!sc'R!sc%SQ59Q!vX+S9T!uxy!x%%!tyJ!tc%!wZ+S9U!$Lf~!$PY%`O2S9V!tnI!%qK$!vf%D!$?:,S9W!tvZ!|a:9O6S9X!t\BN!t\-?O2S9Y!{3L!t\Q:O6S9Z!y}BU!t\-9O2S9[!t\L!t#?g02SI!{--Q!#uM+9VO3O3!~,$Q4X!#4V+S9\!#>gH!z[%!s^+!$DH&!$DPTi2m4__x!#b_$mi2n4__x!$_e$ni2o4__x!#O;$o!#?K$i2p4__p!#F5$pi2q4__p!$QC$q!#>V>!#]W%7f1O2f6O2S9]!#D>%!#t-%MO2S9^!#Hm%!sG$_!#DS$1\Q9!&Ra$Q5>O!$_i&!#J_$!sS$7O2S9`!sH%1!%H?'af4O!%5X$b!%$#&PO2S9a!s|,aQ2RO2S9bQ9`!t#73O2S9c!ti$!t#05O2Q!tl$!sx%d!sx,d!sx&eQ9cO!$ST/8!sK$f8!}4%2S9fQ1rf<Q3?f:!{j$!sS$f>Q3?f6!zE$O!$uK'[!tL09!uM+:!sK%]Q1cf;!s2%fO2f8O3S9g!u@08O2S9h!w'&if9!$Hk?!s+;!$I'6m!s+$n!s+$o!#E4$!s+$p!s+$q!$II%0Q9:O2S9j!s4%fG!#N`$9kO2S9lQ48Q9kfGQ1QO1S9mfGQ1UO1S9nfGQ1MO1!&h^,9:f1f2f3f4f6f8f9f>OA!#F/3|Q9!$lg198Q!#Fr%Q9k!&%k$9kf8!#Fk5~Q90!#FkZ!#C:+E!#CC+!#EO$!#EQ'o!#EQ5!#C019H!#DP,p!sV'!s_+!s8+pQ!#B}9!#B9D!#A$C!#;xW!#@5'7CO3S9q!#;Y/!saBv!#=k/!#=hx!t3&!#=h'!#=;F!#ArWq!t62!#@0F!#<uZ!#<ZB!#:|$!#<Od!#<4B!#=j$!#<%M!#;1J!w|%!#;1e!#;%$!#:y$!#:q-!#:i$!#:aD!#:P-9!$7}$Q5>!#8K'5!%cA$S9rQ9_!#9E6!~-$!#Xk%9tQ!#:$&9bQ9s!sV-9iQ!#9I&9eQ9h!sA$!#8},5!#8}2;!#8}&!#8C'9!%]{$!#86~!#8639jQ!#7q%:Q9mQ!#7c7k!#7cA!#7Z/!w;%!$}=3!#Q1$Uf!$qp'O4!#5DC!#Nwd7XO3S9u!#4zH!#5]$u!#Ce$!#Ni0S9v!{\+9v!z|I!v$&!#^|%L!z2+9rQ4!z#/9^!y_$!s1$t!#Ab%!xC5f0Q9kQ9:f2!#;D0!#xo2!#bV$!#b@'8oQ8l!#cu%{!s:-sO2Q9!#mo%O!#x>&;O1f9!#x>$;O1f:O6Q2WeO4i2r3D5!$3K$ri2s5DW47!$$^$si2t5DW46!&`$$ti2u3P1!sB%ui2v2P!s]%vi2w2P!s>%wi2x4P!sh'xi2y4P!sg'yO!&;e&!&`I$!sd%!%#2%i2z3HA!%#i$zi2{2F!%#o${i2|2L!s2%|i2}2HP!s2$}!s+$9i2~2HM!s2$~i301mpB0130i311!sZ$3!&kO$4i321V!s7$2o").
Qed.
End CANSEC2.
