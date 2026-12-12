(*              (Part D, FG,           item 3): BSE's stage facts, generic in the block function's SAFE (so U and P
   share them,                         ): Defl6x_G.bsafe_f CS s f Y at a block entry Y that FG's invariant reaches
   (       's ZdDeflSafeG7U.BSE: BUSY, nothing pending, and DeflInvCore's dcore on the record-free copy set_gzhead Y 0).
   - bsafe_f_ZB: at a record-free ZB state, from F0b's pieces (DeflInvCore.cfunc_inv / bd_inv, ZdSafe0bU.bd_facts /
     trl_facts; the block function's SAFE from the premise CS0, F0b's csafe_of / csafe_ofP), as dsafe6h_Y's block and
     trailer clauses at X4g;
   - bsafe_f_gz: bsafe_f reads no gzhead, given the same for CS (CSgz: the five arms' transfers and FB6's);
   - BSE_gen: the two together at the block entry. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz
  DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 RefDeflMidOk RefDeflateRel DeflateInv DeflInvCore FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdSafe0aU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflBseU () := KReplay.lz_vm "##iZI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4bool00C!trk>Ref!tu&Hdr5;blocks_cond!tp83iffI!s?8and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!sD@2!sD=8positive!si?!sK,!spH3C!xqx;cs_avail_in!t0y7ds_strm!t+y:set_gzhead!xV>t!sB<3pow!thy<ds_looka!tj$!t1x9!vy$atus!t-y8ds_level!z:z!y0%ategy!}v82eq00K!#3}@1!x+z!{~+outC!tQ;3fst!#7Ak9!tN&Lz!#5H$!#7<'!t/k7!t/&Arun_compress_func!uW=sndK!uW~ate02!#7{8notI!#6~>!v6m9SendModel4BINV!#32<mu!{pz>ds_lit_bufsize!#6%yds_pending!t/l5T!s<$tr_align!s~r?tr_stored_!yG$!~i<6option02C9!tOZ3D6S!vL$6_M_free7fp_pre6!sx_U8!sx$h_M6bd_st!w>m!|Y,=flush!xG'!#6E8or!#6EC2!~D~!~D$4!#B'?3!#?b|wrap!y,g5!y,$6bst_s!#?6=ad!#>'y8cs_adler!zPi7trl!zQp!#E,3total_in!#JV<prod!#7nm!tP'GzSw03gzP!#MLx5cstrm!#MD-7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!#It$!t9?NReflexive_partial_app!t:>!sa,:respectful!sM5>!sM+_Prop@and_iff!t#HFr!tb,roper_proxy!sY?I!sY,!sc0!s\7!vL3=iff_!u}+!sV-Program6Basics4imp!u_EIiff_!s&+!w}A!u5,?eq!ua1<!z9Z4D17b2DU2Zd:ZdDeflBseU2Gz7gz_BINV!t$u:gz_!#;4&!w2D;!wd'ity!}py<gzsw_!#7`&!t1x?!t1'!#AFr!t40B!t4$!#=6/!vP~_!#Sn&!y6x!#8|zGzSw2D!u6$!#Cs1!t9x3=!t9'!#F-$!vJt9gz_!#>a%!t&yd!wM|0@!y]-ateg!~>z=!t5'!#VYx!t2$>!uA,!#Xmw!t3$A!u?+!#[,&K!#@y@1!{:yF!tV$!#U'4!z?t>gz_!#ec-!#E_dx_G7bsafe_f".
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Set Default Proof Using "All".
Section B.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Hypothesis HILEN : ILEN < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.
Variable CS : deflate_state -> Z -> Prop.
Hypothesis CS0 : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CS X f.

(** bsafe_f at a record-free block entry (dsafe6h_Y's block and trailer clauses, at Y0 in place of X4g) *)
Lemma bsafe_f_ZB : forall s Y0, PBL = ds_lit_bufsize s * 4 -> ZB ws hs PBL ILEN OCAP tot0 Y0 ->
  ds_status Y0 = BUSY_STATE -> Defl6x_G.bsafe_f CS s f Y0.
Proof.
  intros s Y0 EP ZB0 SB. pose proof ZB0 as (D0 & P0 & PO0).
  pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D0) as BB0. pose proof (dcore_status_range _ _ _ _ _ _ _ D0) as SR0.
  unfold Defl6x_G.bsafe_f. cbv zeta. rewrite <- EP.
  split; [exact Hf|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  { (* the block function *)
    intros BC.
    destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f
                (ZdSafe0bU.Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB0 SB ltac:(lia)) as (_ & CP).
    rewrite (surjective_pairing (run_compress_func Y0 f)) in CP. cbv beta iota in CP.
    change (fst (run_compress_func Y0 f)) with (Defl6x_G.X5f f Y0) in CP.
    change (snd (run_compress_func Y0 f)) with (Defl6x_G.BSf f Y0) in CP.
    destruct CP as (D5 & SB5 & FL5 & R5).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D5) as BB5.
    split; [exact (CS0 _ ZB0 SB)|].
    split; [lia|].
    intros EBD. rewrite EBD in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & MA5 & NF4 & NF0).
    assert (ZB5 : ZB ws hs PBL ILEN OCAP tot0 (Defl6x_G.X5f f Y0)) by (split; [exact D5 | split; assumption]).
    destruct (bd_inv _ _ _ _ _ _ HPBL f _ ZB5 SB5 SN5 LK5 MA5) as (BOK & _).
    destruct BOK as (B1 & B2 & _ & _).
    destruct (ZdSafe0bU.bd_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ ZB5 SB5 SN5 LK5 MA5) as (FP6 & AO6).
    split; [unfold Z_FINISH, Z_NO_FLUSH in *; lia|].
    split; [intros F1; exact (B1 F1)|].
    split; [intros F1 F5; exact (B2 F1 F5)|].
    split; [exact FP6|]. split; [exact AO6|].
    intros _. rewrite LK5. lia. }
  (* the trailer *)
  intros CASE.
  assert (T7 : ZB ws hs PBL ILEN OCAP tot0 (Defl6x_G.X7f f Y0)
               /\ (f = 4 -> ds_status (Defl6x_G.X7f f Y0) = FINISH_STATE)).
  { unfold Defl6x_G.X7f. destruct CASE as [[BCf F0] | [BCt EBS]].
    - rewrite BCf. cbv beta iota. split; [exact ZB0|]. intros F4.
      exfalso. unfold blocks_cond in BCf. rewrite SB in BCf.
      replace (f =? Z_NO_FLUSH) with false in BCf by (rewrite F4; reflexivity).
      cbn [negb andb Z.eqb] in BCf. rewrite Bool.orb_true_r in BCf. discriminate BCf.
    - rewrite BCt. cbv beta iota.
      destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f
                  (ZdSafe0bU.Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB0 SB ltac:(lia)) as (_ & CP).
      rewrite (surjective_pairing (run_compress_func Y0 f)) in CP. cbv beta iota in CP.
      change (fst (run_compress_func Y0 f)) with (Defl6x_G.X5f f Y0) in CP.
      change (snd (run_compress_func Y0 f)) with (Defl6x_G.BSf f Y0) in CP.
      destruct CP as (D5 & SB5 & FL5 & R5). rewrite EBS in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & F4).
      unfold Defl6x_G.X6f. rewrite EBS.
      change (Defl6_5_free.bst_st (Defl6x_G.X5f f Y0) finish_done) with (set_status (Defl6x_G.X5f f Y0) 666).
      pose proof (sst_keeps (Defl6x_G.X5f f Y0) 666) as (Qs & Qp & Qpo & _).
      split; [| intros _; exact Qs].
      split; [apply dcore_set_status; [exact D5 | right; split; [reflexivity | split; assumption]]|].
      rewrite Qp, Qpo. split; assumption. }
  destruct T7 as ((D7 & P7 & PO7) & S7).
  pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D7) as BB7.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros F4 W. pose proof (S7 F4) as SF.
  destruct (ZdSafe0bU.trl_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ (conj D7 (conj P7 PO7)) SF W)
    as (FP & W8 & P8).
  split; [exact FP|]. split; [exact W8|]. split; [exact P8|]. split; [lia|].
  intros _. split; lia.
Qed.
End B.

(** ** bsafe_f reads no gzhead *)
Section Gz.
Variable g : Z.

Lemma gz_bd_stg : forall f X, bd_stg f (set_gzhead X g) = set_gzhead (bd_stg f X) g.
Proof.
  intros f X. unfold bd_stg.
  destruct (f =? 1); [apply gzsw_tr_align|]. destruct (f =? 5); [reflexivity|].
  destruct (f =? 3); [| apply gzsw_tr_stored_block].
  unfold Defl6_M_free.bd_st. cbv zeta. rewrite gzsw_tr_stored_block, gzsw_clear_hash.
  generalize (clear_hash (tr_stored_block X None 0 0)). intros Y. destruct Y; cbn.
  destruct (_ =? 0); reflexivity.
Qed.
Lemma gz_trl_stg : forall X, trl_stg (set_gzhead X g) = set_gzhead (trl_stg X) g.
Proof. intros X. destruct X. unfold trl_stg. cbn -[tb_post Defl6_6_free.trl_st]. destruct (_ =? 2); reflexivity. Qed.
Lemma gz_bst_st : forall X bs, Defl6_5_free.bst_st (set_gzhead X g) bs = set_gzhead (Defl6_5_free.bst_st X bs) g.
Proof. intros X bs. unfold Defl6_5_free.bst_st. destruct bs; destruct X; reflexivity. Qed.
Lemma gz_blocks_cond : forall X f, blocks_cond (set_gzhead X g) f = blocks_cond X f.
Proof. intros X f. destruct X; reflexivity. Qed.
Lemma gz_BINV : forall P X, BINV P (set_gzhead X g) <-> BINV P X.
Proof. intros P X. destruct X; reflexivity. Qed.
Lemma gz_fp_pre6 : forall P X, fp_pre6 P (set_gzhead X g) <-> fp_pre6 P X.
Proof.
  intros P X. unfold fp_pre6. cbv zeta. rewrite gzsw_tr_flush_bits, gz_BINV.
  generalize (tr_flush_bits X). intros X1. destruct X1; reflexivity.
Qed.

Variable CS : deflate_state -> Z -> Prop.
Variable f : Z.
Hypothesis CSgz : forall Y, CS (set_gzhead Y g) f <-> CS Y f.

Lemma bsafe_f_gz : forall s Y, Defl6x_G.bsafe_f CS s f (set_gzhead Y g) <-> Defl6x_G.bsafe_f CS s f Y.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflBseU ()) [] "#'hip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10Q10g001VS11g0024S12g002TS13f0p,1fO2S14Q!s<$48S15g004QS16Q16g004lS17g005HS18!sU%Q17p,1fg005fS19g006DS1:g006iS1;g007NS1<O1O1O1S1=O2O2S1>Q!sy$Q17Q18g0083S1?g009US1@g00;3S1Af1p,1gO2S1B!sc%CO2g00<TS1DQ1Cg00=0S1EQ19Q1;Q!t2%S1F!s6$:!s%-!tK&O1S1GO1O2S1H!tT%I!tT2=MS1JQ1BO1S1KO2Q1DQ1KQ!sT'L!sT2?0S1M!sT&N!sT&N!sT+O!sT2@PS1P!sT&Q!vU$Q1Q!ty';!u7/R!s,%S!sn%T!sn2AoS1U!sn&V!sn&V!sn$RO1S1W!s\%X!wv%CQS1YQ12f0g00CkS1ZO3S1[Q16p,2CSQ1Af2!w&'\!xm']!t@2DKS1^Q!w]$EnS1_!yZ%FKS1`g00GlS1aQ!sd,bO3S1c!u9%d!v4&d!v4&Q1YQ!s[$IOS1eQ10Q1`Q!sX%fg00IlS1gO3Q!z+'KMS1hQ1Yg00KfS1ip,1fQ18O3O1S1jQ!sB$Q!s='WO3S1k!xM%l!si$!sB,9!vz%3S1m!t$%LDS1ng00M\S1og00N9S1pf5O1Q1WO2S1qQ!u]$!tm$aQ1Af4!vD'r!u^'sO3S1tO2S1uQ!{z$O^S1vg00Q?S1wQ1tO1O1Q1qO2O2pB1000!tc$hQ1mO1S1x!u52=!uL%y!sK$nQ1oQ1pf6!t_+z!t_35!t_'{!t_'|O3S1}!y$&vg00RWS1~Q1}g00T6S20Q1iO1Q18Q18O4O1Q1z!tj,!tp+g00TXS21!tP&4!tP'22g00UjS23!t~%!t\13!t\&24!t\&25O3S26O2S27O2!yg/Q!yb'W7S28Q27!}Q&29!yC%29!yC/!x/,!}~+3S2:!st-J!w1$S2;!se&;!se&!uH%O2!s$'!s6,!s0%g00XXS2<!yA'!|2%Y2S2=O3Q1jO2S2!#4T$[!zu%Q!zp,aQ1B!u_'?O3S2@g00YRS2AO3!u1%!uf&g00[3!~:-2Bg00[QS2CQ12Q10f1g00\oS2DQ1cQ!sw%EQ1\n010!s#$20000S2FO1S2G!xJ%2GQ1F!t4+!u{%vQ!sI%H!s<'g00^@S2IQ2H!x-$!x=&3!x=+J!w\1g00^]S2KQ1@!sq$O1S2L!vp&LQ1EQ!#6U%;!s%'RO1S2M!sO%N!}+$2O!tc%k!~Q$8Q!uZ+2Q2DQ26!v^,25O3O2S2PQ24!u`1O1!te%21Q1qg00`<S2Q!sm&3Q2DQ1t!wM-s!sm%RQ1r!vO3SO1S2T!uZ&YQ1iQ2CQ28Q2TO1S2UO1!s6$!sL$V!#3x&!vk-UO1S2W!uv&W!uv-:Q1G!zD$2S2X!wK0g00aJS2Y!v`$S!sJ%!tI'VQ1F!t4&7Q2IQ1v!uJ&4!uJ$}!uJ-|O3O2Q1{!uG3ZO1Q19Q2MO1S2[O2!}t$!tm$!t@%Z!#3u$!wo-!w]$!tw$\!{v5!~T/!|05!s$,!u&$!#=C/Q1?Q1@f!}k&]!tS&]!}k+!sP/Jf!u}&D!s2&!sL8M!sL-M!sL<P!sL'7!s2&Q!#;h$!sL1U!sL-!s2$!{U$O!xv+2Q13f1!}r'^Q1ZO3S2_!#;W&f2!#@c&!#4_2!#5H-!sL'S2`O3S2a!v%%b!v%&b!#;3/!{\-!sS$cQ!#;%'!#:D$m!s+$nQ!#9j0f!#6G'dO3S2eO2S2f!t^$vQ1wQ2e!#9T8xQ!#98+!#9%/f5!sv'gO3S2h!vA&vQ1~Q2hQ!#8kIQ21Q22Q!#8R4f3!t,'iO3S2jO2S2k!ve828Q2k!#8A&l!vQ&l!vQ'!#8$12eO1S2m!sL&m!#8$IQ!#7{,Q2^Q!#7w,n!u;$_!#7w4!y&,oO3S2pQ!#7q3Q2B!#5%'Q13!xr,qQ2DQ2aQ2cO2f2!}n3rO1S2s!w5%2s!#7`7!sI$t!s<+2IQ2t!#7[$!#7L2Q!#7G%r!v]%u!v7&uQ!#6z:Q13!wa,v!tw$j!zP-iO3O2f3!u&3wO1S2xO!#70+Q!#7'&Q13!zX,y!sv$e!sv-d!sv$!#7z1S2zO1S2{O!#734{O1S2|!#73%!sL$}!#735|O1S2~!ub&~Q!#6v1!#5W&z!v2$30O!#6t'}!#6t9Q13!{u+31!u;$h!u;-g!u;$5!u;232O1Q!#6w532!}@$!#6b^S33O2i201bpB0120Q11g00blS34!tb%O2S35g00cLS36Q1`p,1gQ1a!#No'37O3Q35Q15!uc$!#7U$!#LJ$!#Kz$!#KR$!#Jh$XQ!{i&6Q!#I`0!#5>1f1O3S38!vt%!#Bz%3!#Bz&S3:!|R2!sU%;Q1gO3S3!}7%!#57;f3O3S3=O!#43'wQ3=!t8%>!#5'Jf4O3S3?!sj,~Q3?!#4w4S3@!#4zNf2O3S3AO2S3BO!#4n93B!#4n%3C!v5&C!#4n93=O1S3D!sL&D!#4n1S3EO!#4q=!#4[9f0O3Q2AO3S3!#3R+!#4O3!#4D$38Q3;O2S3G!#E&43HO1S3I!v^%3I!#4H6!sI%!#42&!|R$3J!#4H?3H!v7%!#SC%3K!#4H<!#4=$3A!uO,2O3O2S3L!#DD@!#4:+!#4/$3=!sh,3!sh%M!#D?43NO1S3OO!#4233OO1S3P!#42$!sL%Q!#4243PO1S3R!uL&R!#4293N!#C}/3Q!#4/:!#3|$3?!u0,4!u0%S!#D$43T!#4#9T!#4#cQ!#4#$11ppB0121Q35Q!#3z&!#3S0!v%+?Q1@Q1\O1S3UO1S3V!v1&V!#D-8!sQ&!#Gp%3W!#D-8!sL&X!sL&X!#D-8!sL&YO!zp%Y!#D-8!sL&Z!sL&Z!#D-32q!#C{$3!#XT+!#Ql&!sq1!#C|0!#6w'!#5?$\O3S3]!{S%^!u-&^!#D#9!sS%_!#D#;z!t473O3S3`O3S3aO!#5}-a!#D#$!#5$,!sm$!#5z-oQ1pf7!#OP&3b!t,74O3S3cO3S3dO!#6@-d!#D953bO!#6=81q!#D93!t0,2O3S3eO3S3fO2S3gO!#6L:g!#6L&h!vf&h!#6L:aO1S3i!sL&i!#D<Wq!#D<,3jQ16Q3!#U53!u:,0O3!#6k%O!#6h<!#4v$]Q3_O2!#4i3S3kO1S3l!zM&l!#6e7!sI$mO!#6e-m!#6e%!{G3!#6e%k!vP%n!v&&n!#6e=!#5{$f!uU-e!#Pq$r!#6c<z!#6c+!#4Y%a!sf-`!#QY83oO1S3pO!#6a4pO1S3q!#6a%!sL$r!#6a5qO1S3s!uH&s!#6a:o!#6a0r!#Cj=6!#AU&t!u9$d!u9-c!u9%A!sJ$gO2S3u!uD3v!#6u&3!#O?&!tO%v!#6ud1!#SZ92!xD%w!uz&w!#SZ92!#SZ,2!#SZ;!sL,M!sL<P!sL'7!s2&!#SZ9!sL,!s2$!#6R,!#6D+!#K-&!s<$:Q!#D18zQ!#C|&3>!#4s?3bQ!#Cb&3@!#40?3BO2Q!#B$@!~G+!#Ah?vQ3G!#Lz33xO1S3y!tX&y!}u8!sI$zO!}u/z!}uAx!xW%{!wg%3{!}u@3Lf4!}aK3M!#L#4|O1S3}O!}M5}O1S3~!}M&|O1S40!}M6~O1S4!ya&41!}M;|!}M040!#A0;tQ3Sf6!tr242!|{94!#MsdO2f0!~T'1!tS$2!#@i?Af7!~q&43!wl$44!ur&4!#@q943O1S45!sL&5!#M8&46!sO1M!sO&7!sO&7!sO+8!sO1P!sO&9!z3%49!}K&S4:!sO1U!sO&;!sO&;!}N&S4!}2%!#rE/8!uL'=!#5l%4!uu2!#@}$!#VX$4?!ts&?!#@a/f3!#OE$4@!s^$!~:2oQ1pf;!#?]&4AQ3uO2S4B!t/$!#@K$u!x=$4A!ws,S4C!sf$!#@N3<!so+DQ43O2S4E!so'~Q43!#@554DO!y-2S4FQ!|5&!sz$:!sz+G!#@G'{O2S4HO2S4I!v-628Q4H!#@-%4J!v3&J!x$+K!#@13uO1S4!#jW%4L!#@1?S4M!sl%N!#4X+!#n00f2!#OO$4!~|$S4P!tp,!#4h,f1Q2DQ1rf!vD$QQ4=!|l3RO1S4S!y<&S!#4r6!sI%!#jN&!}i$4T!#mO-9!vY+UO!#5%64!#zS$4!#J-%4VQ!#l}@1{f4O2S4WQ1Af9!zZ'X!#5>;4AQ!#lw03uf5O2S4YQ1Af:!sg'Z!uq3[O1S4\O!#5S34\O1S4]!#5S$!sL%^!#5S44]O1S4_!uJ&_!#5S94[!#5S0^!#l\?43f6O2S4`Q1Af;!u/'a!u/3b!#5h&4!#V=%!t:&b!#?e|7!x1%c!ue&c!{M+d!sS1J!sP$!#?h&7!#?B'S4e!sO1M!sO-M!sO0f!sO1P!sO'7!s2&!#5I'g!sO1U!sO-U!#LR'O2S4h!sL$!#?t+8!#O9:f4!u]%!#Jf%4!#Jf&S4jQ!#5/74A!ww%kQ!#4w&f6!#4v'S4l!~-,!sX%!#4y,4Df7O!#Mu+f7!#4e2S4n!#4h%S4o!#4k2pQ!{b&!#4\&!{X%q!uL7!{:$qO1S4!#7h%!#Go%4s!#Mc8!u9$!x1'6!w`-t!tL'uO2S4vO!y_2S4wO2S4x!#4a%!#4A>f4!#4@$yf8!{C3zO1S4{!v8%4{!#4?7!sI$|O!#4?-|!#4?$!#40:!#g#$4}!uo&}!#40@f5!#4/$~f9!#3{Kf6!wH$50f:!uH251O1S5!u;'!#3n,52O1S53!#3n$!sL%4!#3n453O1S5!#?%%55!#3n951!#3n/54!#3n>f7!zt$56f;!tz37!#3a857!#BKi1g00dfS58Q1@!yr$58!#BQ:f0!zE+!s2$!zE'59Q16Q!#Ay$!#AV$!#A3$4!#Tz,1Z!#Zg$5:Q!#<1-!sF/!#UB+5;Q16Q5:Q!#<:%5<Q!zw24QO1S5!#Kd%5=!zS8!sI$>!zS/5>!zSAQ!zS$5!#B-%5?!zS74W!z244YO1S5@!yf6@O1S5A!#:V%!sL$B!yf6AO1S5!#hl%5C!#:V:Y!yf1B!yf54`!#9}9`!yBVS5DO!yC0Q!y%+!#9Y$!#96$!#8k$!#8H$!#7}$5:Q!#3x&S5EQ!x&6yO1S5F!x&&F!x&&S5G!v40!sL%HO2S5I!u\,5H!x0,S5JQ!x36!s^$KO1S5!#C`%5L!x6&S5M!x91~O1S5NO2S5OQ!x?/50O1S5P!x?6PO1S5Q!#3#%!sL$R!x?6!z8$S!tL&S!#3#:0!z+%TO2S5U!xE'R!xE556!~a:6!xE+S5VO2S5W!#8G'5XO2S5YO2S5Z!xTA[O2S5!si$]O2S5^O2S5_O2S5`O2S5aO2S5bO2i221cpB0122Q1!#3&$@f2!#344!y1&!~i:5!s2%!#L:2!$,$,^!$,$-!#HA%5c!#36%!zP45bO2!tc,1i!#;e'i!tc6!t?'f!v>$dQ1Df0!#4p'e!u#E4j!t_+f!t_?i231z!td$3!td,2!td;4!tHJ!#@z,!#NC$!#MD$!#Lv$!#LI0f3O2S5gQ1Df3!#LB?!uC%h!v|D!u>+M!v|=!u>%!vf&!u>^4u!tt9i!tt-S5jO2S5k!tz@P!tzC!#FU'5dQ17f0!#FD&5lQ!t%BU!t%I!#G5'!t/+!#F|$5mQ5jO!w0>0Q1A!#Ds&!sW$n!#K?%5o!sC$!tDF!#71'1!wCF21Q4Gf!#4Q&!}N,!#F$$!#co$O1S5p!#5$%p!}W+!ws:q!|-A41d!ud$4!ud-Df2f1O2S5r!ub's!ub}Q1AQ4q!t7'tO2S5u!ur8Q5t!us'v!us&v!us1S5wO2S5x!uy1!uv'!#;B2!$:N+!s2%!#@F5!sI'!#8O+!$:w'!#@F9!$=4%5y!tp&y!#@E5!#g;&!#;'+f3!t6+!$1[-!s>%1S5zO1Q2C!s4$!#;#4zO1S5!#d?%5{!#;#8!so%O!$1W'!sr$!#:|3f4!#:{7!#O^$!#S@`!|d+!y~-1wf2O!$Vg&5|!yyl!#Q6$!#^}&!u`$!#^w-Q!y73S5}!y:;!z[$y!tq'~O1S60!yJ%60!#Ab&61Q!wV0!sL$!s?$!v{-62!#Ab,64Q!yO4!s^$O1S6!#L:%65!#ND7AQ4~!t]%O1O2S6!sm$!#N/+AQ50!t|&67O1S68O2S69Q!yp268O1S6:O1S6;Q2CQ!sR%<O3S6=Q!yv2!sM%>!td&>!yv&S6?Q!yy1!sk$!yz-6<!yv$S6@!u|,1v!tq$!#sA&6A!z-/S6B!#B-+6A!#GMV6CO!z5F~f2!#VL36D!tb'E!zFz!{X&6!{X'!#fM26F!sZ$!#XR&!#f3&f!#ew8Q5wO!||2S6G!sB&!u}B58!z-$r!#D`;!uaU!u3:!zn$n!uf,!u=9S6!#AN1!}D0!|m%!|Z%!|G4!#F++!s2%!#J{&6IQ1kQ!|+%!{e%!{?%!zt1!#6u$S6JQ!zc%!z?'!#5^$\O2S6KO!#5Hc!#G6'v!#5H%O1S6L!#@AJ!y|Of3!#5?0!vv3S6M!vyB!#NS$!vV;5U!vG,5V!v8MS6N!v;;!#CN'vQ6DO1S6O!v7u!#bG,6!#_\$!zf0f4!|nKQ!vv'!uEG!|n$!uBk!u-5!#c{36R!u&6!sB'S!x`0!{f$f!{a$!$Ep$7Q2If!#@f,S6UQ!x|M!se%4!#7p-V!y6P!vlC2C!vlV!uj+!tp&Bf!#Ct$f!#Co&S6W!u=$I!s+$JQ!ug+1DQ18f!sH$XQ!uq+!#:t%;f3!#Ak$!u{+!s?$f3!#;4%YQ!#UP+!una!#HZ$8Q5nO1S6Z!#:>&[!#:>k!yk%6R!sM$!#HB5!#4Z&\!#>:%\!#K1A6]!|J'!#P|$GQ!v}8!#Z~$!vs1Q!#ZY&6?Q5XO!vVZ!#L2-Q!yI$S6^!vV'_!vV~!vV1Q1AQ4r!#C+'1S6`!v`&`!v`Ca!v`N21Q4Af3O2S6bQ1!#Cg/!#JV%6cQ!#^Q6!sF,!$s+%6d!#C\'e!wEc!#?C$6ZO1S6f!#?Fl!w9?!$6o,^!$6o-!w';g!w'SQ1AQ5P!y_'hO2S6iQ!w81Q6hO1S6jO1!w986jO1S6k!w5&k!#Nc&!w2]2!#3%/6^O1S6l!tp'm!{Q{4vO2S6n!vq5o!s3%S6p!~[I!v]0f3!vT9!#Rt&D!#O+&!zc'q!#3&c!#?W$l!#9JS!uUW!yT$Q!#G''!u_-!#aN&!uN'r!uN^!#;r,!uN~!uN+f3!u?%5Y!t}\5!$?T%1\O2!s1%f!sK$S6sg00fDS6tp-0Q15g00g>S6u!uDu!#kVA6!{U$wO2S6xO2S6yO2S6zO2S6{O2S6!#|R&!|qa!$%2$4pQ!|f7!#W?%S6~Q!t[$70O2S71O2S72O2S73O2S74O2S75O2S76g00goS77p-0!s%%i251BpB1125!vh%hj!s?%!wF$5O4S78!%#b$iQS79Q1>g00jCS7:!wB+k6!s1,lS7;O3S7<Q1>O4S7=Q6|Q75Q!t@-!t;+Q!t$$Q79Q4dQ!sv'Q7<Q4dO4S7>Q6{Q74!saCe!sa1eO4S7?Q6zQ73!saCf!sa1fO4S7@Q6yQ72!saCg!sa1gO4S7AQ6xQ71!saCh!sa1hO4S7BQ6wQ70Q79Q6pQ6~!sj;g00l\S7Cg00m:S7DQ5:!st05:O4S7E!$?D'4!$mx&7!#T-$!#CE0!#={$7G!#6B$7G!#po&7H!}z$`f2!$?;$7I!zL,!$12+G!$=8$7J!#Ty&wf5O1O1Q4GO2S7!#Rw'!sV$!#K_'!#X;'~f6!$>h6AO2S7L!}+1Q!#<V%UQ!#k1+!{:$M!#63%!#j&8Q7M!#g6%7!%7j%7N!$1%95!#9?'!s2$!v#+O!|z'S7PO2S7Q!~]07RO2S7SO2S7T!xL$!w'$7HQ!vO:f!}:$UQ!v:,S7V!v=1kQ!us3S7WQ!tF3XO2S7YO2S7Z!z+B7F!y607FO4S7[Q7SQ7Y!saCH!sa1HO4S7\Q7RQ7X!sa<7CQ7DQ7I!sa1IO4S7]!v27UQ1rO2S7^!y[,!#gs$4UO2S7_!uj,`!vG0!z4,~f5!y^7!zB$a!vi3bQ!$EK-8!#kq%S7c!yp-3O2S7d!yp'S7eQ!ys9d!ys'f!ys&f!ys:4!ys-4!ys+!yp,gO2S7hO2S7iO2S7j!{5&!vH3!{Y%kQ!v3/l!v31UQ!ui5mQ!t&%nO2S7oO2S7p!xgB1l!x+01lO4S7qQ7jQ7o!y/$`Q7l!xpB1m!sj1mO!#`$$nQ7cQ2!u@$r!xa,3!xa$7cO2S7s!uu&nQ7c!wR%tQ!s;$79Q7rQ7tf0Q7s!s%$!yy/sO4O6O;Q7iQ7n!sR$bQ7m!ttCx!tt1xO4!vi'!zO+~f4!yv7!z]$u!#5:+!s\%kQ!s:-!tJBy!tJ1y!v@%!v5,~f!$Ma6!vC%v!vC%7tQ!s1$!v9/v!s%$!v9/v!v9%O;Q7h!s%$!sC/h!sC$!sE$O;O;S7wO;Q6vQ6!sk16vO4S7x!sO,!sv$5bQ5bg00n5S7yp-0Q5bO2S7zO9i265lemmapB0126g00na!#CG%S7{Q15Q21Q3bQ5oO2!s1'n!|~%|Q!#C^&Q6uQ7!}2%!#AyN4wO2S7!#AP&7!#AP%80O2S81O2S82O2S83O2S84O2S85O2S86!{{C>Q7=Q75Q8!#@[F>Q74Q8!#@JF?Q73Q8!#@9F@Q72Q8!#@$FAQ71Q8!#?oFBQ70Q8!#?^$~Q7~!zrB5:Q7EQ7Z!sh$!#;36!#:m$7WQ!#=H'7MO2Q7PO!#G_087O2S88O2S89!#:`E[Q7YQ88!#:OE\Q7XQ87!#:>E]Q7p!u/-!s+%m!u/&7cQ7dO2S8:Q7gO2S8;O2S8<O2S8=O2!#6>EqQ7oQ8=!u$C!#6h07lO4Q7nQ8<!s^C!#6\07mO4Q7hQ8;!sC$eQ8:f0Q7g!s%$!sN/g!~h'!~M+8>!~M,!~<8Q7zO9!}{'10;S8?!}c'S8@Q!~#+6_!~#+6^O2O2!}|08!}|L7~Q5[O2S8AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8G!}eH85Q8F!}eH84Q8E!}eH83Q8D!}eH82Q8C!}eH81Q8B!}eH80Q8A!y4C~!xd1~O4Q6vQ5[!~<C<!#Jj0<O!#vL,!$$|$2Df3f2O2S8HO1S8!%,y%8!%,y&S8!$C'$!#]l&!sL%KO2S8L!sn'IQ8K!#m_$7cO2S8M!t2,!$$y'!s^%NO1S8O!#Aq$8O!#w`&8P!$%#+5!xz$QQ!$2I-2Q!$Cq$8R!#J;/!#_p,8RO1S8SO1Q5N!#_p48SO1S8T!tE&T!$Ho:!$&k$8UO!$Hr'N!$CS50!$$N'A!sw%5T!$$A5S8V!#C<18WO2S8XO2S8YO2S8Z!tP%!v}%!vj%!vW%!v+%!uy/8RO2Q!sw5!|b$\O2S8]O2S8^O2S8_!y_B8J!y#08JO4Q8ZQ8^!s^CL!s^1LO4Q8YQ8]!s^CM!s^1MO4Q8XQ8\!s^CP!s^1PO4Q8WQ8!{WC1k!#Ba0kO4S8`!yr&8IO2S8aQ!#Q2/Q!$K8$8b!yr<bO1S8cO1Q5F!yr6cO1S8!#js%8d!yr75KO1S8e!ym,F!$Oa5~!ym+!#Tj%8U!ym8f!#Eb'!u?/8bO2Q!sB-!vCA8a!v{1a!~t%!#;k$!v2%!}e%g!#MI'8h!v54gO1S8iO1Q8I!v56iO1S8j!uA&j!v578N!$2X,!#3v$!v2-5H!v,&U!sj&e!v,8!%K}%!u1%8gO2S8lQ!s<$79Q8hQ8lf0Q8kQ8!y-18k!#;}2!s$3!#;q3Q!#;l$6^O2Q15!#Z&$3u!#Z&%8m!$d6$!%%;&8nO2S8o!#;w0G!sw$!#;&FFQ5a!#;&HEQ5`!#;&HDQ5_!#;&HCQ5^!#;&HBQ5]!#;&HAQ5\!#:g%5E!#:SB:Q7EQ89!$h+'7!vt'pQ!#E7$q!sq$FQ8pf0Q88Q88!xL18O4O6S8rO;Q5[Q5[!#;K0[!xj3!xZ4p,4CSgzf6O1g011XS8s!sf';!za$>!{V1?!$_b%O1S8t!zn&t!#\`&8uQ16Q4t!sY1M!$g:,M!$g:-8v!sO1P!sO'7!$M&'!$LV$8w!sO1U!sO-!$LP%!$Kv$8xQ!#Mb$8!$IN&2<Q!$`1'!#aM$1!$uR$8y!}]$8_!|t/!s$+4!s0'Q2CQ6m!v;$2FS8zQ!#t6&O6Q1v!sA'3iS8{!sA/28Q6_!sA$5OS8|Q!#}?&O6Q1@Q6[O1S8}g0178S8~Q!$%5'90O6Q2QQ5s!sb$8[S91Q5rO1!sy%5oO1S92Q8|Q!$N#'93O6Q2C!sY$Q8zQ!$K\&!tn%!s<%{!s<26EO1S94Q8{Q!$=p'95!sX&|O1S96Q8{!$EX097!u2%!sx%~!sx0~Q1\!$>r398g01:8!$?42!s\$5S99O6Q1w!%AL$9:g01;c!%rQ'9;O6Q2DQ1\f1O2g01=G!$N2$O6!$|N'\O2S9<g01>c!$Q4'9=O6Q1U!${t$9>g01@?!%6H'9?O6Q1P!sC&@g01Af!sC,AO6Q1M!sC&Bg01CJ!sC,CO6Q3Wg01DoS9D!tu,EO6Q4LQ9D!sQ,FO6Q3UQ8~!sL,G!vW%!t%%HQ8~!sT,IO6!$#<'!$iH6!$h}F2=!$h}$9J!$h}82=!$h},9KQ16Q9J!$h}&9!%y2,!$cy%=O1S9M!|l%9M!#GB&9N!}6-v!sL&OO2S9P!se'IQ9O!$5{,9QQ16Q!$?Q$!$cN+XO1O2S9RQ!$Hg-4ZO1S9SO2S9T!u/'!#<k&9SO1S9UO1S9V!sh$!sR$WO3S9XQ!~t0vQ!sM%Y!#3r$9Y!#yp&9Z!tX$J!s~&9W!$4;$9[!u0,1vQ4a!$H=/9\Q!$@m]1!#P>H9J!$hO+9]Q!wT4f8O!$T3+8O!$7B'9^!un/!sL%S9_!uF/!#gF'!wT&`!vK0!$T<$!%Y;$9a!vO&a!#Kl&9b!w{/f9!t,%cQ!$TB-:O!$TB8:!sz%d!$TB$:!$TB69dO1S9e!tD&e!$TB9!so&fO2S9g!$&++:O!$TH5;!$TH8;O!$hD'9hO2S9!$`%%O2S9!{t$kO2S9l!xF?S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO!$-5,!$h?Y9JQ!$gd'!xv%!}%%!|n%!|[%!w^%!|K%!|8%!{j%!{G%9gQ!{9%9\Q9h!zyMS9!$2h,!wP$!uG11!$h{@!$h_:9JQ!$hL'!t0=!$hG^9JQ!$g9'!t0F!$g9U9JQ!$fM&S9v!t3$S9wO2S9x!t9@!$fPI5lQ!soB!$f>O5mQ9w!u{Bv!swO!#4S%v!zO0!$G;$!$G%$!zOJ6V!zOP!u9/!u;72C!u;^!$FU$!#6&$!#5k$!u;%!$FK$!#9v-9V!$FK&!uE+6YQ!#3J+!u=a!$Bf%!$X@+S9y!$:7P!w^,^!uI9!#7X$!$A5-6c!#7;/6eQ9j!u=[!$D}&!$lXR9JQ!$k<'!u6G!$?J'!#9S$!vK'zO2S9{!uQ,!#>l%zO1S9|!#9s>|O1S9!%1C%9}!#9s&!u~ES9~!v%D|!v%U!$e3&!t+E!$_bR9JQ!$^2'!t+CiQ!$YjR9JQ!$X~'!t+=!}i'!$W_R9JQ!$VN'!t+C0Q!$O\R9JQ!$NL'!w>E!$Ds$!}a%O1S:!$gi&:1!tDUa!{_N!{D1!$Ci$!}s/q!}sc58Q!$KKR9JQ!$J?'!u:UQ1AQ9!$,s%S:2!uG-S:!}_4:2O1S:!%RC%:4!}_M!uj;!$bH,:0!#96SJQ!$I=':5!urN!uO%6r!u/^!$F;,!u/U!t{P1!$F;%!y~+9k!u%[6s!#aI/!t|t!#I,A:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<!#NbO!$E?':=Q!t#%>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:D!#d&G:<Q:C!#d&G:;Q:B!#d&G::Q:A!#d&G:9Q:@!#d&G:8Q:?!#d&G:7Q:>Q79Q:5Q:=!#d&A9!#qV09JO4S:EQ7TQ7ZQ7wO;Q:6Q:6!sK0:6O4S:F!#cZ19tQ9tQ!$1:$9tO2S:G!#iA'7{Q!$0b1:D!xhN!$0W':H!xh&IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:O!xhICQ:N!xhIBQ:M!xhIAQ:L!xhI@Q:K!xhI?Q:J!xhI>Q:I!xh$=Q:H!xhE:EQ7ZQ89Q8>!xW+!xF:!x;-!$'9-9y!$'9'!#=1%2!$'=1:O!xWK:HQ9mO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:V!xKINQ:U!xKIMQ:T!xKILQ:S!xKIKQ:R!xKIJQ:Q!xKIIQ:P!sPB:!$GV0:HO4Q:6Q9!$?kB9!#|\09L!$'=3!%YP+!s2%!#^B&:WQ!#>m,!sL%S:X!sa'I!s;&!$'4,:YQ1!#^B3!%\K$:Z!#?N%Z!#^B&:[!#^B/!#_I$:\Q!$'40f9!%$?'!#^K69!t'%!%`]$!s4$!#@u4]O1S:!&'1%:^!#^K9!so&_O!%3j,9!#^H6:!$':29f!#yD6:`!#<+0S:aO2S:bO2S:!vI$d!tR%!w'%!vt%!v]%!v6%!v#/!u^&2Q!s{5eO2S:fO2S:gO2S:hO2S:i!y`CW!y`1WO4Q:dQ:h!s^CX!s^1XO4Q:cQ:g!s^CY!s^1YO4Q:bQ:f!s^C!#vj0:[O4Q:aQ:e!{XB1kQ!$','!{D'S:jQ!$'10f8!yo@!#f8$:k!yo%8!yo8kO1S:!&KP%:l!yo:!so&m!yo/8!yo79!$'<2:_!yo8n!s7'Q!uJ/!u%&2Q!sF-!vEA:j!v}1j!$'@3f7!vA,S:o!vD6!~:&p!vD%7!vD8pO1S:q!uI&q!vD:!%6z0!#46+!vA18!vA+!$'P%:m!vA8rO!$'P,!tu&2S:sQ!s@$79Q:oQ:sf0Q:rQ:r!u}1r!$'TC!#;|4?!#;k-Q!$'21:VQ9t!#:wHUQ9s!#:wHTQ9r!#:wHSQ9q!#:wHRQ9p!#:wHQQ9o!#:wHPQ9n!#:\%9]!#:HBJQ:EQ89Q8qQ8rO;Q9mQ9!$Ea09m!$&N3!wT3!$&N,Q!$&I7!$%z-!$%W$!$%4$!$$i$9J!$$i/!#wu'!$$\%:i!#NU6!$$\0:1!#~g$!#Wn&!#~5$!s<%{!s</8}Q!$#v$8Q9yO1Q8|!#c6/O6Q92Q93O6Q94Q95O6Q96Q97O6Q98Q99O6Q9:Q9;O6Q9<Q9=!$$h$3uO1Q91!zJ$6Q2C!s7%8z!#{Z&!t\%!s;%{!s;-9>Q9?O6Q9@Q9AO6Q9BQ!#},%Q!#|u'!#|j%9GO6Q9HQ9IO6n0112001020101pB212!w8$!w5+!~j,!&&E${!#39$!$-Y%:!$-Y':!$|E1J!sQ$S:!%MB%:!%MB&S:!$-&1M!sO&x!sO&x!sO+y!sO1P!sO&zO2Q17Q:z!$-|&:{!sO1U!sO&|!sO&|!$-|&:}!sL$YQ12Q31!#~T$:~!yS$m!si1!&D1/g01FWS;!&,d&1A!&A++!s;'f2f1O4S;1O3S;!$$g%!&9l+!s=%3O4S;4O3S;5!vb$;6!uh%;6!$aP&1!&?u0!sS%7!&Dm:4U!tV5!tk94f!tJ$8O3S;9!tk4!s=$:O4S;;O3S;<O!%uN'wQ;<O!$eE&!#:5'1!%v%1G!tUK5f4O4S;=O3S;>!tU4!s=$?O4S;@O3S;A!tU,~Q;A!$fC9!#B-0Q!#9'+!&Et1!tgA3f2O4S;BO3S;C!tg4!s=$DO4S;EO3S;FO2S;G!#:@$!yG228Q;!&m;$1S;H!xL&H!$fv8!vy$S;I!sL&I!$fv1O!#ZL/!wD-!$-8-31!$-8,;JQ16Q:~!y\4!uq@1f0O4S;KO3!un4KO3S;LO4!&G/C!&BE$;5Q;7O2Q!&B//100S;MO1S;N!x>%;NQ!%qV5!sI%!&TS&7Q2IQ;!$/Q%!&8f$!#K\2!sX$O1S;P!v^&P!&d8?!$>4&;Q!tx$F!u\-EO3O2Q43!u'1!$'B&!#B{&!sq,!&$,%S;R!sq$<!sq-;!sq%=!uv3SO1S;!&tA5;TO1S;!&tA%!sL%!&tA5;UO1S;!&SO%;W!$Q$9;!&t#0;!&t#:Q13f9!u9'X!u9$!&Z#+Q;@!u9%X!u93Y!#F[2!tD&YO!%Z9c1!#9`8!$x|$S;!#Q-%;Z!#5{'6Q7!'01/Q1M!$wH,M!$wH,!sL1P!sL'7!s2&!&Fr9!sL,U!'+G'!sL%!#8z%n!sX1!~Y$;!%<Y$;[!t}&[!#7z0;3!#7l=;!&>/%!#6q%9!#6qF;>O!#5v->!#5vX;CO2S;\O!#4{:\!#4{&!&x<%;]!#4{:9O1S;!#TS%;^!#4{M!#4e1;L!#3sH2Q;3O2!&D~3;_O1S;`!v:%;`!#3r7!sI$aO!#3r-a!#3r@_!u{%!&Ex%;b!#3r<!#3g%CQ;DO2f7!&,w<!#3[,!#3P%9Q;:O2!&0A3;cO1S;!#Vl%!#3D/dO1S;e!#3D%!sL$f!#3D5eO1S;g!u0&g!#3D:c!#3D0f!#3D:!#39%>Q;?O2!&0O2S;h!#3,9h!#3,cS;iO2e!#Ep/!#EH$!#D}$!#DZ$!#D7$!#Cl$!#C^E!&[6+!#C$%jO3S;!&YX$;!#Un%;l!#B{:!sS$m!#B{F!t5-8O3S;nO3S;oO!~R/o!#BEO!sw-=O3S;pO3S;qO!~o/q!#Aga!t1-BO3S;rO3S;sO2S;tO!#34:!%p-&;!&z=%;u!#34:oO1S;!#J8%;v!#34\!&`H4Q;K!&`IE!#3K%kQ;m!#@@2!{-$wO1S;x!vo%;x!#3L7!sI$yO!#3L-y!#3L@w!v;%!&l:%;z!#3LCs!z+-r!#@54!#3XCo!sf-n!#@&4!u`${O1S;!%?0&!#3d-|O1S;}!#3d%!sL$~!#3d5}O1S<0!uH%<0!#3d:{!#3d0~!#3dAq!u--p!#?w4000S<1!#3p8<1!#?wd;iO2ei272bspB0127i282X5!s2$8f1f0O2n2001121010121124120!sF$1Q37O1!'@j%!$/-&<!'+`&<3g01G7!&}U$!sC$3O6Q13Q!sH,4g01Hd!&}w&O6!#T:><!#?Z$<!%qi%<5!#A,7J!sN$S<!#P|%<6!sL8M!sL&!&WK%<7!#Ay8!sL&8O!|%$<8!&qA9!sL%!#@e%<9!#Ay,!#L#$<4!#T'$<:!&WP+!'AN%!sq1!#7V02?O3S<;!ul%<!tx&<!#7G02@!#79:22Q2!u{$!#6t&2!&5K%!xy-!sQ$!#6t'u!sR'~Q1t!'5A6!'$?,!#6O/2J!#6O'cO2S<=O!#629<=!#62%<!%u8%<>!#62926O1S<!&?5%<?!#P=V<4!#P=+Q16Q<!''Q2Q<!#69D13!wq,2DQ<;Q2@O2Q1B!}X3@O1S<!#Tt%<A!#6B6!sI%!'&L&!~i$<B!#6B$!%<0$!&h@&S<CO!#6Q6<@!vZ%!$QJ%<D!#Ok>!'Px'Q!'GO5!#6G,22!#OV-!&xq+!'EK5S<EO1S<FO!#6=3<FO1S<G!#6=$!sL%H!#6=4<GO1S<!#UY%<I!#6=9<E!#6=/<H!#OA<Q!'Pt&Q!'FZ6<J!#63&1!#l>%!t/&JO!#O+{!&@#$<!'+E%<K!#4Q8!&J+,J!&J+,!sL1M!sL-M!sL<P!sL'7!s2&!#OL9!sL,!s2$!#4Q31!#4Q&L!$mR'1!#4PEoO3S<!#WB$<!%J5%<N!#4P1p!#4P>jO!#4P-j!#4P@!'C`+~Q2e!#4PX2aO2S<OO!#4P:O!#4P&!#Ya%<P!#4P:jO1S<Q!sL&Q!#4PV1!#4P2L!#Co37!&}-D^Q2DQ<MQ2pO2f1!{k3RO1S<!&dB%<!&dB7!sI%!&dB/<!&dB%!#47:!&d3$<!#u,%<U!#474!%EO%!#3g'2wO1S<VO!#3A4VO1S<WO1Q2x!#395WO1S<!'/W%<X!#3992w!#39/2x!#3942z!~k330!~a`!#N]$g01JES<Y!|@-Q<2O4Q!s90f0O4O2ei291YpB0129i2:1!#BM$:o").
Qed.
End Gz.

(** ** BSE's stage facts at a block entry FG's invariant reaches, generic in the block SAFE *)
Theorem BSE_gen : forall (CS : deflate_state -> Z -> Prop) s f ws hs PBL ILEN OCAP tot0 Y,
  (forall Y', CS (set_gzhead Y' 0) f <-> CS Y' f) ->
  (forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CS X f) ->
  0 <= f <= 5 -> 512 <= PBL -> PBL = ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
  ds_status Y = BUSY_STATE -> ds_pending Y = 0 -> ds_pending_out Y = 0 ->
  dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0) -> Defl6x_G.bsafe_f CS s f Y.
Proof.
  intros CS s f ws hs PBL ILEN OCAP tot0 Y CSgz CS0 Hf HP EP HI HO SY PY POY D0.
  apply (proj1 (bsafe_f_gz 0 CS f CSgz s Y)).
  apply (bsafe_f_ZB ws hs PBL ILEN OCAP tot0 HP HO HI f Hf CS CS0 s (set_gzhead Y 0) EP).
  - split; [exact D0|]. split; [exact PY | exact POY].
  - exact SY.
Qed.
