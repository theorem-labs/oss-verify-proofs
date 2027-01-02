(** * ZReproL0B — config (0, 15) emitter, part B: deflate_stored, the
    trailer, room arithmetic, and the byte-exact shape theorem
    [zr_deflate_l0_shape].  Continues [ZReproL0] (part A: the dst_loop
    characterisation).

    Rests on the 2026-08-19 factoring of [deflate_stored] into
    [dst_win_update]/[dst_highwater]/[dst_tail] (Deflate.v): the original
    monolithic let-tower was kernel-intractable (conversion zeta-expands
    let-towers eagerly; cbv zeta alone OOMs 50 GB), and with the pieces
    FOLDED the tower's zeta stays linear and every projection fact below
    is a small destruct + conversion. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  GtAdlerChunk GtAdlerLoop ZRepro ZReproL0.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproL0B () := KReplay.lz_vm "#$xhI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C89OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit8ZReproL0;zlen_nonnegC56Stdlib6ZArith6BinInt1Z2leK!t^?1C:!t^b4Spec8PngModel5Chunk4zlenK!vF15Logic2eq01!v`=bool00!uD<3ltb!uE@2!sD=8positive01!sKG3I!u5;0K!u5A2C!s`76eq_ind!uQ=ad!sC>mul!u'G2!ytm:zr_nblocks!te=sub!sC<6shiftr!v'88!v'%_r!t%=div!sC=pow!sC<7div_posK!}]A1I4!sg&9micromega:ZM!s1';!s|%!va$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!|i=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yL@CZ!sT$Checker_sound!#34A1!sxA=!sx0C!z$<4find!ze@!w/J5!#9A=t!tN69SatDivModCZ_div!#:/%!#:6B!}\$mod!~}83not!#3^<modulo!sF<=mod_pos_bou!{v4!t-&and!#9\=!sh$neg!sh%!sM+5!uf$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3:mul!v\$le!sJ<B!sF%_lower!tj%!#5:A2K!yr@!#5:/2!y5D5Psatz06!sOK5!sOK7!sOK!~@=3nat!sEC1!t5K4!#3r=3Pol!#?#>1Z!#4Y7!w<;1!}i@3!#74E5!sJF!snG7!~}I!#7xE!#7QE5!}M85False!#D,>eq!#?V=eqb_eq!tKE4!#4C<eqb_neq!sG<;!}9&mon!#4/<?!#A/$!~,$pow!#Brd6!#Br$@zr_deflate!#4H%!t#c9!#Cs&B:zr_l0_room!#Kgm!#Dn%_po!#Dr<>pow_pos!#9#%!y/84Tru!y-?:pow!sf&!xmE7!}s>N02I!#>cB0I!#MHp7D!xB%3DSt!#Jz=!tM'1K!tM~!t's!#Ot$8DeflGeom!t-uTrees3TSt01I!t%w4Tree!#U%>!#N:+0K!tO}!vVs8ZBitsOut2BW!yh}L!w]$!{7;:comparison!{]>!sL/1!sLH2!sLH3!ukz5ZStrm!#YMs!t,'=!#8O&reset!#8Om5zr_g0!u+z8defl_new!#;Qj;ZR_STRATEGY!#75y5DfOut0!v1{7!x7&!t,r4Base8Z_FINISH!u2z9setD_strm!{L{setZ_availout!wH{!t3$in!t,z6d!v@w!xN$<Z_STREAM_END!u5{zs_ou!#3hn<!#E9$strea!yO{:INIT_STATEC!#<|v7tr_init!t'x6ts_new!v9z4d_ls!t&r8Checksum9adler32_z!v8x9Z_UNKNOWN!#HJzLSt00C!#V=;orb!~#w7Z_BLOCK!#?rz!#:a$1!u1w>!#42+RROR!vY<4andb!{9z<!#;+$!~N&!tP<neg!x+x;Z_BUF!uv&!|gr!#Hn&6bw_!#;It!|d%5ts_b!#3u}ts!t&z>setD_lastflush!t4z;zs!#?i~late=!u6$_pending!zbw4Z_OK!}5{!#\{+dy!t2z5zs_in!#aG<le!#3cz4RANK!#}`;sy!#@Qz5d_cfg!t'z8d_statu!}P{6d_wrap!}H{!#K>%!u7~:BUSY!#Dow!#3]+lib_header!t1{!#U{'u!#LLz:GZIP!vF~te;gzip!vFy!#H=%set!#;Ft!#=P'7bw!#JIv!~$+setZ_out!#F3<ap!}?{!#TN$tota!#;c};zs!t1+I!wkz2BW!#[$s4Base:Z_NO_FLUSH!$0`<prod!#me{:BlockState!#][{<ls_lookahead!#:Q{ispatc!#Cmz?Z_PARTIAL!wu%!t5z7setD!#G9t!#4y$8tr_alig!#8<z<Z_FUL!v?~!v?+l!#=o{clear_ha!#JNs!wI%?tr_stored_block!#5kzsetL_inser!#6vz?!t1$!#}P$ta!t5|=!t5$str!t3~e?!#A@&trail!#?/t!#z}$dg_level!u;z>!u;'!yv%!u:x;dg_strateg!#O1z>Z_HUFFMAN_ONLY!#4Yz!vK'huff!t2z5Z_RL!#Fv{!#I3'leI!xYw9!t7&Fn!#>Vs!{v&cfg_func!xQ~!xQ$fast!t2~!t2$slow!#okmA!~&1_l!$Znm<ts_bw_!#LEw!#7\'ls!#8i,!$X19x!#FSs!$1^,!#GVz!$'?%!$Z;=prod!$/S{!#H}-4!x'z7zs_done!#PA+5Lists7ListDef3m!#ZYs4Base2u8!{Lm>z!#BG+ody!|Mnzr!sx$_fu!#=a{;zs_d!yg&!u0d<GtAdler!$d`$AdWf!syd;!sy&Loop?!s0$TracksDone!#5\m7zr_put4!t~pJadler_t!u#$!{N$_at!$5>i!w109adwf!#Zz$!s~p5AdVa!z8{8zs_!v?$!t-r!#~A'5ad_wf!$[#'!#3`$4List9app_assoc!#?Uw4be32!z[n>zr_be32_bridg!{]oB!#KT1_l!#Z7z;d!#uu~!#:O$!#`,&in!xc+4Bool!s'$:orb_true_r!#Atn!#v-/_bw!xfq!#k_+_l0!uK6<andb_fals!uMg!$?q%:!$TD+".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   5.  deflate_stored at the level-0 geometry.
   ========================================================================== *)

Definition zr_g0 : DeflGeom := defl_geom_wrap 1 0 15 8 0.

Lemma zr_fuel_ok : forall len aout,
  0 <= len -> len <= aout ->
  (S (Z.to_nat (len / 65535)) <= Z.to_nat (aout / 5) + 3)%nat.
Proof.
  intros len aout Hl Ha.
  assert (Hd : len / 65535 <= aout / 5).
  { transitivity (len / 5).
    - apply Z.div_le_compat_l; lia.
    - apply Z.div_le_mono; lia. }
  assert (H0 : 0 <= len / 65535) by (apply Z.div_pos; lia).
  lia.
Qed.

(** Projection facts for the factored pieces — the only way this file
    looks inside them.  Each is a guard-destruct plus conversion. *)
Lemma d_strm_win_update : forall g used s, d_strm (dst_win_update g used s) = d_strm s.
Proof.
  intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity.
Qed.

Lemma d_cfg_win_update : forall g used s, d_cfg (dst_win_update g used s) = d_cfg s.
Proof.
  intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity.
Qed.

Lemma d_status_win_update : forall g used s,
  d_status (dst_win_update g used s) = d_status s.
Proof.
  intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity.
Qed.

Lemma d_lastflush_win_update : forall g used s,
  d_lastflush (dst_win_update g used s) = d_lastflush s.
Proof.
  intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity.
Qed.

Lemma d_wrap_win_update : forall g used s, d_wrap (dst_win_update g used s) = d_wrap s.
Proof.
  intros g used s. unfold dst_win_update. destruct (Z.eqb used 0); reflexivity.
Qed.

Lemma ts_bw_win_update : forall g used s,
  ts_bw (d_ts (dst_win_update g used s)) = ts_bw (d_ts s).
Proof.
  intros g used s. unfold dst_win_update.
  destruct (Z.eqb used 0); [reflexivity|].
  destruct (Z.leb (dg_w_size g) used); [reflexivity|].
  destruct ((Z.leb (ls_windowsize (d_ls s) - ls_strstart (d_ls s)) used)
              && (Z.ltb (ts_matches (d_ts s)) 2)); reflexivity.
Qed.

Lemma d_strm_highwater : forall s, d_strm (dst_highwater s) = d_strm s.
Proof.
  intros s. unfold dst_highwater.
  destruct (Z.ltb (ls_highwater (d_ls s)) (ls_strstart (d_ls s))); reflexivity.
Qed.

Lemma d_cfg_highwater : forall s, d_cfg (dst_highwater s) = d_cfg s.
Proof.
  intros s. unfold dst_highwater.
  destruct (Z.ltb (ls_highwater (d_ls s)) (ls_strstart (d_ls s))); reflexivity.
Qed.

Lemma d_status_highwater : forall s, d_status (dst_highwater s) = d_status s.
Proof.
  intros s. unfold dst_highwater.
  destruct (Z.ltb (ls_highwater (d_ls s)) (ls_strstart (d_ls s))); reflexivity.
Qed.

Lemma d_lastflush_highwater : forall s, d_lastflush (dst_highwater s) = d_lastflush s.
Proof.
  intros s. unfold dst_highwater.
  destruct (Z.ltb (ls_highwater (d_ls s)) (ls_strstart (d_ls s))); reflexivity.
Qed.

Lemma d_wrap_highwater : forall s, d_wrap (dst_highwater s) = d_wrap s.
Proof.
  intros s. unfold dst_highwater.
  destruct (Z.ltb (ls_highwater (d_ls s)) (ls_strstart (d_ls s))); reflexivity.
Qed.

Lemma d_ts_highwater : forall s, d_ts (dst_highwater s) = d_ts s.
Proof.
  intros s. unfold dst_highwater.
  destruct (Z.ltb (ls_highwater (d_ls s)) (ls_strstart (d_ls s))); reflexivity.
Qed.

Lemma DSt_eta : forall s,
  s = mkDSt (d_cfg s) (d_status s) (d_lastflush s) (d_wrap s) (d_ts s)
            (d_ls s) (d_strm s).
Proof. intro s. destruct s. reflexivity. Qed.

Lemma deflate_stored_l0 :
  forall status lastf ts ls xin xdone xout aout tin tout ad dt,
  ts_bw ts = bw_init ->
  ls_strstart ls = ls_blockstart ls ->
  zlen xin + 5 * zr_nblocks xin <= aout ->
  exists ts3 ls3 st',
    deflate_stored Z_FINISH
      (mkDSt zr_g0 status lastf 1 ts ls
         (mkZStrm xin xdone xout aout tin tout ad dt))
    = (FinishDone, mkDSt zr_g0 status lastf 1 ts3 ls3 st')
    /\ ts_bw ts3 = bw_init
    /\ zs_in st' = []
    /\ zs_done st' = xdone ++ map u8 xin
    /\ zs_out st' = xout ++ zr_stored_body (zr_body_fuel xin) xin
    /\ zs_availout st' = aout - (5 * zr_nblocks xin + zlen xin)
    /\ zs_datatype st' = dt
    /\ (forall A, AdWf A ->
          AdlerTracksDone A (mkZStrm xin xdone xout aout tin tout ad dt) ->
          AdlerTracksDone A st').
Proof.
  intros status lastf ts ls xin xdone xout aout tin tout ad dt Hbw Hss Ha.
  pose proof (zlen_nonneg xin) as Hxn.
  pose proof (nblocks_pos xin) as Hnbp.
  unfold deflate_stored. cbv zeta.
  cbn [d_cfg d_strm zs_in zs_availout].
  replace (zmin (dg_pending_buf_size zr_g0 - 5) (dg_w_size zr_g0)) with 32768
    by reflexivity.
  destruct (dst_loop_l0 (Z.to_nat (aout / 5) + 3) xin zr_g0 status lastf ts ls
              xdone xout aout tin tout ad dt Hbw Hss Ha
              ltac:(apply zr_fuel_ok; lia))
    as [st' [Heq [Hin [Hdn [Hout [Hav [Hdt Htr]]]]]]].
  rewrite Heq.
  cbn [fst snd d_strm].
  replace (1 =? 0) with false by reflexivity.
  cbn [negb].
  set (S1 := mkDSt zr_g0 status lastf 1 (set_bw bw_init ts) ls st').
  set (USED := zlen xin - zlen (zs_in st')).
  exists (d_ts (dst_highwater (dst_win_update zr_g0 USED S1))).
  exists (d_ls (dst_highwater (dst_win_update zr_g0 USED S1))).
  exists st'.
  split.
  { f_equal.
    rewrite (DSt_eta (dst_highwater (dst_win_update zr_g0 USED S1))) at 1.
    rewrite d_cfg_highwater, d_cfg_win_update.
    rewrite d_status_highwater, d_status_win_update.
    rewrite d_lastflush_highwater, d_lastflush_win_update.
    rewrite d_wrap_highwater, d_wrap_win_update.
    rewrite d_strm_highwater, d_strm_win_update.
    reflexivity. }
  split.
  { rewrite d_ts_highwater, ts_bw_win_update. subst S1. cbn [d_ts].
    exact (ts_bw_set_bw _ _). }
  split; [exact Hin|].
  split; [exact Hdn|].
  split; [exact Hout|].
  split; [exact Hav|].
  split; [exact Hdt|].
  exact Htr.
Qed.

(* ==========================================================================
   6.  The trailer: 4 adler bytes MSB-first through [putShortMSB], then
       the big-endian bridge to [Chunk.be32].
   ========================================================================== *)

(** The bytes exactly as [deflate_trailer]'s two [putShortMSB]s emit them. *)
Definition zr_put4 (ad : Z) : list Z :=
  [u8 (Z.shiftr (Z.shiftr ad 16) 8); u8 (Z.land (Z.shiftr ad 16) 255);
   u8 (Z.shiftr (Z.land ad 65535) 8); u8 (Z.land (Z.land ad 65535) 255)].

(** [flush_pending] for the four-byte trailer queue. *)
Lemma flush_pending_bw4 :
  forall c1 c2 c3 c4 ts0 cfg status lastf wrap ls st,
  4 <= zs_availout st ->
  flush_pending
    (mkDSt cfg status lastf wrap
       (set_bw {| bw_out := [c1;c2;c3;c4]; bw_buf := 0; bw_valid := 0 |} ts0)
       ls st)
  = mkDSt cfg status lastf wrap (set_bw bw_init ts0) ls
      (setZ_out (zs_out st ++ [c1;c2;c3;c4])
        (setZ_availout (zs_availout st - 4)
          (setZ_totalout (zs_totalout st + 4) st))).
Proof.
  intros c1 c2 c3 c4 ts0 cfg status lastf wrap ls st Hav.
  unfold flush_pending. cbv zeta.
  unfold tr_flush_bits.
  cbn [d_ts d_strm].
  replace (zlen (bw_out (ts_bw (set_bw
             (bw_flush (ts_bw (set_bw {| bw_out := [c1;c2;c3;c4];
                                         bw_buf := 0; bw_valid := 0 |} ts0)))
             (set_bw {| bw_out := [c1;c2;c3;c4];
                        bw_buf := 0; bw_valid := 0 |} ts0)))))
    with 4 by reflexivity.
  destruct (zs_availout st <? 4) eqn:E1; [apply Z.ltb_lt in E1; lia|].
  reflexivity.
Qed.

Lemma deflate_trailer_l0 :
  forall status lastf ts3 ls3 xi xd xo av ti to ad dt,
  ts_bw ts3 = bw_init ->
  4 <= av ->
  deflate_trailer
    (mkDSt zr_g0 status lastf 1 ts3 ls3 (mkZStrm xi xd xo av ti to ad dt))
  = DfRet Z_STREAM_END
      (mkDSt zr_g0 status lastf (-1) (set_bw bw_init ts3) ls3
         (mkZStrm xi xd (xo ++ zr_put4 ad) (av - 4) ti (to + 4) ad dt)).
Proof.
  intros status lastf ts3 ls3 xi xd xo av ti to ad dt Hbw Hav.
  unfold deflate_trailer. cbv zeta.
  cbn [d_wrap d_ts d_strm d_cfg d_status d_lastflush d_ls
       zs_adler zs_availout zs_out zs_totalout].
  replace (1 =? 2) with false by reflexivity.
  unfold putShortMSB.
  rewrite Hbw.
  rewrite !ts_bw_set_bw.
  unfold bw_put_byte, bw_init.
  cbn [bw_out bw_buf bw_valid app].
  unfold setD_ts. zcbn.
  rewrite flush_pending_bw4 by (zcbn; lia).
  zcbn.
  replace (0 <? 1) with true by reflexivity.
  unfold setD_wrap. zcbn.
  replace (zlen (@nil Z)) with 0 by reflexivity.
  replace (0 =? 0) with true by reflexivity.
  zcbn.
  unfold zr_put4.
  reflexivity.
Qed.

(** The slice arithmetic behind the big-endian bridge. *)
Lemma zr_slice_16_8 : forall a, 0 <= a -> (a mod 65536) / 256 = (a / 256) mod 256.
Proof.
  intros a Ha.
  rewrite (Z.div_mod a 65536) at 2 by lia.
  set (q := a / 65536). set (r := a mod 65536).
  assert (Hr : 0 <= r < 65536) by (apply Z.mod_pos_bound; lia).
  replace (65536 * q + r) with (q * 256 * 256 + r) by ring.
  rewrite Z.div_add_l by lia.
  replace (q * 256 + r / 256) with (r / 256 + q * 256) by ring.
  rewrite Z_mod_plus_full.
  rewrite Z.mod_small; [reflexivity|].
  split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia].
Qed.

Lemma zr_mod_16_8 : forall a, (a mod 65536) mod 256 = a mod 256.
Proof.
  intros a.
  rewrite (Z.div_mod a 65536) at 2 by lia.
  replace (65536 * (a / 65536) + a mod 65536)
    with (a mod 65536 + (a / 65536 * 256) * 256) by ring.
  rewrite Z_mod_plus_full. reflexivity.
Qed.

Lemma zr_be32_bridge : forall ad, 0 <= ad -> zr_put4 ad = be32 ad.
Proof.
  intros ad Ha. unfold zr_put4, be32, u8.
  replace 255 with (Z.ones 8) by reflexivity.
  replace 65535 with (Z.ones 16) by reflexivity.
  rewrite !Z.land_ones by lia.
  rewrite Z.shiftr_shiftr by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  replace (2 ^ 24) with 16777216 by reflexivity.
  replace (2 ^ 16) with 65536 by reflexivity.
  replace (2 ^ 8) with 256 by reflexivity.
  rewrite zr_slice_16_8 by lia.
  rewrite zr_mod_16_8.
  rewrite !Z.mod_mod by lia.
  reflexivity.
Qed.

(* ==========================================================================
   7.  Room: the deflateBound margin covers header + blocks + trailer.
   ========================================================================== *)

Lemma zr_l0_room : forall (x : list Z),
  zlen x + 5 * zr_nblocks x + 6 <= zr_deflate_bound 15 (zlen x) - 2.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproL0B ()) [] "#&/kp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000PS11O1g000nf0!s/$2DS12g002`S13g003>S14f0O1O2Q14f1O1Q11g004XS15g0052S16g005RS17g005oS18g006MS19Q!s%$g0072S1:O1O1S1;O1S1<O1S1=Q13O2S1>O2g007WS1?Q!sr$81S1@Q1>O3g008QS1AQ16Q1@!s+$2g008mS1BQ1Bf2g009JS1CQ18!t8%9gS1DQ!t;'EO1S1Fg00:LS1Gf4O1O2O2!sS$D!tk$!sN&HO1S1I!tV$;aS1JQ1BQ!s+&!s%&!t9$<>S1Kf!sf+!s\$LO1S1MO2S1NO2Q!sE/!u`$OO1S1PO2S1Q!sE/9Q!s_%RO1S1SO2S1TO!s@+!s~$UO1S1VO2Q1IO2!up$1f0Q13!s1%Q17Q1=Q1=O2S1W!uG-DQ!uu-XO1S1Y!s2%ZQ1In010!s#$20000!s41!v5,!sc&[O2O2i201bpB0120Q15!tJ$WO2Q!wp$!wX$WO3Q!wf1!vN&3Q1CQ1FQ1Gf5!w='IO2S1\Q!v~83Q1Kf3Q1M!sQ%!s2$!vV$]!s5+!vF$^O2Q!v66!uU5O2Q!u:%!u5%g00<^S1_!z}%=<S1`!xB$=YS1aQ1[!tH$S1bO2!v}$2Q!tw<f!t%$!te$!t[2I!tB+i211z!tG$1Q!tB$Q1`f2Q!t8&!uN$c!t8EQ1`f3Q1bO2O2S1d!tG%!tB<!t=<!vV$e!t=Bd!t;&cO2O2!t8%!t3?5!ss$!vL$?!s1$8!z:'!s%;!zK$fO1!s$3S1gO1S1hQ1b!yb&1Q1h!tz'!v#$4!yb,6!yb-!vT94Q1`f4f0!sM%`f4!uJ&!s2&e!s2%!uREc!uR6g!u#%iO1S1jQ1c!u#,j!u#05!u#,7!u#D5Q1`f5Q1h!tt'5!u3,5!u#NeO!wSMDQ1i!wQ5!wW'kQ1e!uQ,k!uQ06!uQ,8!uQD6Q1`f6!uQ-6Q1j!s2+!u]'!uQ=g00>6S1lf5!w$$!u^%4!vr%!ub%f5!s7'3S1meS1nQ1m!~B%>WS1og00?7S1pO1Q10Q1pO1g00?cS1qQ11f1O2S1rg00@AS1sQ!#;S%@_S1tg00ACS1u!s;'AnS1vg00BMS1wQ1wg00BmS1xg00CMS1yQ!sQ&Q1vQ!sG$Q!sB$D1S1z!t^%D\S1{!u8$3O2S1|g00E?S1}g00EfS1~!sA$:O2S20O4g00FIS21O7S22g00FiS23Q1wO1Q22O8g00GK!tA,xO2S24g00Gmf0f2!#7Q$g00H_S25!vI&6g00I?f0f2O2Q25O3dg00I!xK%3f1O3O4S26i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!wu$5S27!yB'!#5|%!s0$1O2pB1000pB1!sL$8f0f7f8O2i267__arith!sv$6i277heq_len!s7$7Q!x?&oQ!x22JJS29!uu&!x$%Q!wK9Q!wF$Q!w6$JhS2:Q!wL&jO2S2;O4Q21O7Q24Q26!ul%!u`%!uW%g00KOS2<Q13!sX&=f0!tz%!to%O4!u\%!}d&!{D&lf6!|G$!zp'8!zp-6!s7'3S2>eS2?Q2>g00KkS2@f7Q1jf8O3S2A!s~'!tD$B!t4,8!s9&C!vu'S2Dg00L\S2E!sC+Fg00M=S2G!~q'jQ13O3S2HO1S2I!tY&9!}^$C!sD$`f9!u5&g00MVS2J!s7+O3!t7'Kg00N6S2L!sB&S2MQ2=g00N]S2N!tr&2Jf:!sD&OO2Q2<Q2O!sp&!sn'Pg00O8S2Q!sP+RQ2<!tt&2S2SQ2N!s7&2Jf;!sJ&T!yi%2T!sL$!st,Ug00O_S2V!sP+WQ2H!up'`f<!s<&X!uz$!s\'Yg00PES2Z!sF+[!s\,2Jf=!s<&\f=!s[,]Q1`!s@+^!sP&>!s6&_!s6$7Q!{G$@fAO2!{<'81r!s1$8i291q!s1$9i2:2H!y}%:i2;2H!sT%;i2<2H1!s2$<i2=2H!z-%=i2>1H!s1$>i2?7__sat15!s7$?!|;&!yb$Q2AQ2DQ2FQ2KQ2MQ2PQ2RQ2UQ2WQ2YQ2[Q2]Q!u2&!#>j$!|k1Q!|fRQ!|a,kO2S2`!|aBQ!|\&!sS$a!|\08!v8%!v2%!v+%!u~%!ux%!us%!uh/!}4/6!sy$!z}$Pkf7!#Gt&!s%D<!#;O:O1S2b!}z,9!}z-7!s7'3S2ceQ2cQ2@f8Q1kf9O3!ta'!uW$d!to,9!to&!yb%Q2@!|S$f:O3Q!~>/:!|:0Q2E!s8&Q!}m+;!}m0!{Z%O2Q2T!}a,Q2L!s?&Q2=Q!}Q/!{S'e!}Q&e!t=2Q!sH&Q!};0\!}1&\!}10Q2V!{s&!|~0!{v'f!|~-Q2Z!s>&!|s0?!sQ&gf?!sP+1`!s=&!sJ&@!sJ&h!s6$EfA!vf$Q!#52+k!#52%iO1S2j!vC&B!vC'kQ1`fB!wB&Q2J!s2+!vJ/!s:%Q2a!vJ0C!x3&k!vJ&k!x02Q!sH&!vD$k!#4j%l!vU'kQ2JfD!si&m!v_&m!v_4!sH%Q2i!v_,E!s[&n!v_2E!sQ22JfF!sQ&ofF!v_/!s=%!sJ&G!sJ&p!~Lp2bO2S2q!~L&S2r!~OB!sV%s!~O'S2ti2@2r!s5%@i2A2q!s2%Ai2B2H!~j%Bi2C2H7!s2$Ci2D2H!t/%Di2E2H!#5T$Ei2F2H4!s2$F!s+$!#3NGi2G!#6C$!u&&Gi2H!s7&!t>%!#6k$7!~/&CQ2bQ1`f7!u?&uO2f7!#>&$8Q!#3--:!#3-,8!s7'3S2veS2wQ2v!~W%2bf:O3S2x!z+'!s{$y!~e/2b!#;'-zQ2@f:Q1kf;O3S2{Q!#3a-;!zW0S2|Q2@!~^$f<O3S2}!#3g+2X!sL,~Q2E!~n'30!#3f+=!#3f+2^O2!~\$!#;I'31Q2L!#;I&3!#3e1_!|7&_!#3[/S33Q2Q!~u'34!#3a0g!|$&g!#=l035Q2V!~~'36!#3g/!~p%!#=d-37Q2Z!#30&38!#3j/A!s<$fA!sS,9Q1`!s=&S3:!sM&B!s6&;!#3m%!~[&3<Q!#3Z'D!#3Z/D!#3Z'm!v>/=Q2L!~U'3>!#3Y2!~9&3?!vH%3?!x$13@Q2Q!sK+AQ!#3T/o!vH&o!vH2BQ2V!~g'3C!#3P/!~Y%!vH0DQ2Z!~q'3E!#3S/H!s<$fH!sS,FQ1`!s=&S3G!sM&I!s6&H!vH&J!z|%3I!#7:+2b!#7:$3JO1S3K!v^&K!v^&!|X%K!{H&Q2J!s2+!tH,LQ2L!s=&S3MQ2s!ve0L!s?&N!ve&N!|<13OQ2Q!sK+P!zR$!t`$2S3Q!vp&2bQ2JfM!sJ&R!vz%3R!vz2SQ2V!sK+TQ3J!vz,!tB%!vz0UQ2Z!s>&S3V!sT,2JfO!s<$fO!sS,WQ1`!s=&S3X!sM&P!s6&Y!s6$!#Dz%RfS!#Dz+I2r!#DL$Ii2J2q!s2%Ji2K3H1!#6p$Ki2L3H1!sX%Li2M3H1!sM%Mi2N3H1!#6f$Ni2O2H!#5|$O!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!#6`M!s+$G!s+$Hi2P!#6[%!sa%P!s+$7Q!#5i%xQ2zQ2{Q2|Q2}Q2~Q30Q31Q32Q33Q34Q35Q36Q37Q38Q39Q!}k%!}a%3<Q3=Q3>Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ!zs%!zi%3IQ3LQ3MQ3OQ3PQ3SQ3TQ3UQ3VQ3WQ!wI%!w?&!#R>$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!vX~!vX%!s+$!vM&!#Fn-8!{Y&g00QOf9Q1h!#Z9&`f9!|i'!#:4';!#:4,9!s7'3S3ZeS3[Q3Z!#9T$2bf;O3S3\Q!#:%-;!|k2]!#9T%kf<O3S3^!#:%/<!~{&_!sV,`Q2@f<Q1jf=O3S3a!#:+,^!sL,bQ2E!#D|'!#:%&>!#:%,fO2Q2_!#C>0!#E%&!#9{-g!#9{%g!#9{/Q2Q!#E,&!#9u/h!#6S%h!#Bw3!#9\%!#9A'3:!#Bm1A!sG3;fB!#Bc-!#9H&c!~:&C!s6&d!#66%!#D$&!#9U&E!#9U+2nO2Q3?!uc1!#D,&!#9H-o!uc&o!#9>/Q2Q!#D1&!#98/p!uc&p!uc4!#8w%!#8\'3G!uc2H!sG3HfI!uc/!#8c$!u`&J!s3,E!#7k%Q!#8T'L!#8T/L!zi'3N!ud1!s?%!#8G/3R!#8=%R!zP0Q2Q!#7I%Q!#8+1!#71&e!#8+%e!un4!#7k%!#7P'3X!un2O!sG3YfP!un/!#7W$!un&Q!s3+!#S[lhO2S3f!#H5&3g!#S^B!sV$h!#S^/!#4v~!#4vWQ!#3z$3\Q3]Q3^Q3`Q3aQ!~a'!yE1>!yE0>!yE'2J!s2+!~o1!yL42Jf?!xv&i!yV&i!yV4?!yV8@!s^&j!yV&j!#3'5!y511`fA!xs&!#321!sN12JfB!s9$!#392!yd-C!s3,EfD!#5p1E!#U[/E!#5B%Q!#E9$jO2S3k!#3D3!#Ue5F!sS&l!v8&l!#633F!#635JfG!s^&!#R6%3m!#3X6!#Uo2H!s9%!#3_3!#Ul2I!s9$!#3f3j!#3f-j!#3f,!#6E0L!#Ht/L!#5o%Q2J!s2+!#3m0!#6S4JfM!#:d%n!v5&n!#6]3M!#6]5JfN!s^&!#Hy%3o!#3w51!#UE2O!#6+%!#3~11!#UB2P!s9$!#4,2!#6u,Q!tL&pQ11p-0!t,$!$'7%R;S3qQ1pg00R[S3rg00SGS3s!sD%T0S3t!s1&YS3u!#4#&g00UBS3v!sA%UkS3wQ!s%$g00VJS3xO1O1S3yO1S3zO2S3{O3Q!s{'ViS3|!s1%WRS3}!s1%X3S3~!#vI$2Q!t$$Q3yO2S40!sa'Q!tY$Q!tT&!#`T'!#te$!s25f!#`L92S41!t/'wQ!ty$2S42O3!t-OR!t%;3!t%'xO2S44O3S45O3O3O3g00XQS46O2!#8S&O3!#nw,Y=S47Q11Q!s+%!#8f%f2Q!#tA$3O2O4f!s>+O4!#9$+t!#9$8!s=92rQ!#s7%g00Y[S48!sd9!#9}A1}Q!#tH%HO2S49!#9}%g00Z?S4:!sc7f5O6O7O8!tN'!u/Qg00ZcS4;!t|U2qg00[GS4<Q1|!tv&O6S4=!tW,!uc@!u]%!$/#%2S4>Q4<g00[nS4?!zy%\QS4@!t9%Q20O3Q49O3!t8'!ufE!w1E4>!#=}&4A!u+I!t^%3f!s/&!#>q%FO2S4B!tr$O3!t#0O8O8O8!#?%:!#wm$i2Q4__x!#|r$Qi2R4__x3!s4$Ri2S4__p!#x?$S!#3j-!#<a-f3O2S4Cf4!#5O'3Jg00]4S4D!s7%S4E!#7T%3!#=u'f2O2f4!#7D,4C!su$C!#LI'!|+$2!s},!s+2125!s+$Q!s+$R!s+$Sf0Q2<!#=u%f?fSf@fDfEfTO!#`s$!#AW~!#AW]O5i2T3Hq!#|e$Ti2U2Hm!s2$U!v2'FQ2uO2Q1`f7!$&@%g00]QS4F!#bS%Q13O!$59$5Q16!#}#$?Q16Q!sH%;!sH&f0O!$8d$!sB-=!sB0!$+&&<!#Po&6Q11f!#6:$!t6$BQ1`Q1JQ14f>O!s>+O2!#@N%!s5'!$6_2O!$+j><!#P[%!$+j$2XO2Q3_O!$6-;V2E!xq%Vf1!uA0<!uA&S4GQ25O3!zl'N!sL+f1f0O2S4H!sF&!zU$2f1O3S4I!zm'!#C>%!sR$3S4K!sd,2f1O2S4L!sd$S4M!z{'M!{G'f2O3S4N!s>%g00]n!t@%f1n20!v1'1!v2$000i2W1m!|m$Wi2X1n!s1$X!u+&4J!uZ$W!s+$Xf0!w8+3!t}%O!#?;&!s='O3S4P!$7z&!ur%!x<'0!x<'!we'S4Q!wX@0Q1`f0!$1D,0!#EK&!s2%!#BE$!$3pE`!#Kn'4RO!$3{'3Q4R!$3<+!tz0!sC$!tk'S4S!tn8!$,K'!t,%jO2S4T!s6,kO2S4U!toB2@!sR'!#D9%!yP%V!#X0+4U!#4'0!sY'jO2Q4V!#X$+4T!sN64fBO1Q2bfAO3!#YX-Q14fC!s@$!#DZ-@!s='1kfBO3!#Y\-Q14fD!s@$!sW4!s=$hfC!#y~+!w/$W!sb0E!sK$!sb4!s=$jfD!#z00Q14fF!s@$!sW/E!um+!#KY&!s7$!#KZ&!wA$2J!wQ,X!#HE/!sc,!#KU,4X!#H<$4X!#KK2!sU,!#KL,!sU$12!sU$!#H30!sU,!#Js&4T!#H,0!sH6!#UO/4T!s:'1!ua'!#K&-!ua-k!y%$!ua'!y|$Y!ua5!#K%24Y!ua&Y!#Jw2!sU,!#Jx,!sU$12!sU$!ua6!#JG/4U!ua6!sH1Y!ua0U!s:'!ua%4fT!x[&!xH-4fU!#87%!#Q$%!s9+!#Q,&!s71!uv0!s?,!#Q41Q14fV!sA&S4Z!v1&Z!xl5!sM,!#Q>1Q14fW!sh+[!vD&[!vD5!sM,!#QH-Q14fX!s>'!vT2!s@-!#QR,Q14fY!sX+!s2$!#NM,!sD1!sV'Z!s8/!w$$[O!}6%!$$S,h!#7T%\O1S4]!w>,\!w>,h!t0&\!sd&!w>+!s7,!w>2!s?'Q3h!w>3]!sA&S4^!w>&^!~q2Q!sM/!w8$!#dR$S4_!wI'h!ss&^!ss+`!wI&`!wI7!sM'Q4\!wI0_!s>'!wI4_!sX4!t?%`!sX+!s2$!wI2!sD,!sV'a!s8/!wI$bO1!~234fc!w3,k!sr&c!sN&!w3+!s7,!w32!s?'!#VJ1Q14fd!sA&S4a!w3&a!~V5!sM,!#VT1Q14fe!sh+b!w$&b!w$7!sM'!#V^-Q14ff!s>'!w$4f!sX4!t?%g!sX+!s2$!w$2!sD,!sV'h!s8/!w$$i!#:p%!#`Y'Q14fj!w$+2b!sr&j!#;@'!sq&!s7,!w$2!s?'!#`m1Q14fk!sA&S4c!w$&c!#<=1Q!sM/!#`w1Q14fl!sh+d!w$&d!w$7!sM'!#a%-Q14fm!s>'!w$4m!sX4!t?%n!sX+!s2$!w$2!sD,!sV'o!s8-!s%%3qQ1pQ3r!#Y-%40!s/'2Q44O3O3Q!#W,8!#Vz%!#Vp$2O2!#Vne!#VGF!#TD&S4e!#S3e!$HJ'S4fQ!$LK-!#VyZQ!tei!$@N&S4g!su+4A!te1!#U%??!s+,1|!#U/%4B!#U2&!#H|+h!#U4$!s=%IO2S4iO3Q1}g00^NS4j!ss-j!t#3!t321|O3!#Wy%>!sz,VO2S4kO3Q!t#$!t+%!s@%[O2S4l!#XK,!#VRB!#VJ$!sb$1!#GN-f!|m+!{c&!#H:,!#U>2!}J$!#Ir;!}b$!{3$3O!#I[;1!#V,7f0fNfUf_f`O!$8T$6i2Y2r!s2%Yi2Z2q!s2%Zi2[3H3!#pi$[i2\3H!#U7%\i2]3H!#UJ%]i2^3H!$8T%^i2_3H!v8&_i2`2r!v8%`i2a2q!s2%ai2b3H2!t4%bi2c3H!v^&ci2d3H!vq&di2e3H2!$'R$ei2f3H2!t[%fi2g2r!sL%gi2h2q!s2%hi2i3H1!ts%ii2j3H1!ts%ji2k3H1!ts%ki2l3H1!ts%li2m3H!$J9%!#Vs$!#Xn~!#XnQi2n!$+w%!sa%ni2o!s7%!w^&oi2p!s7&!vG%pQ4Rf0O!uS%>Q14f?O1!s7+V!t7'012VQ1!#U+$GQ1@!#V%5H!s=%2GQ4IO1!y_%S4m!s7$KO!#Vv'L!sM$S4n!{:'n!sH$N!sY'g00_1!#UZ@q1y!t`$qi2r1x!s1$r!|L'm!zt$q!s+$rQ4O!t'$PO1g00_RQ1Jf=!#3+-of=!$?E/?!$+7,=!s7'3S4peS4qQ4pQ2@f>Q2bf?O3S4r!$+7/?!#<A/S4sQ2@f?Q1kf!uf$t!$+7/@!#@p/S4uQ2@f@Q1hfAO3S4vQ!#QJ,fA!#ER/S4wQ2@fAQ1jfBO3S4x!#QF+3c!sL,yQ2E!$&D&4z!#ur+C!#Kp-!$&U%O2Q3d!$8o,4{Q2L!$&q&4|!#un2!#vm$S4}!#?4%}!#K[/S4~Q2Q!sK'50!#K\/3!#V=%3k!#>~/S51Q2V!#wD&5!#up0F!#KI2S53Q2Z!#wE&54!$,<,mfG!sL,5Q!$=<$!sL$6!zm$J!#vQ%S5!#mx$EfI!#Hk$58Q!#Jx&fJ!#Js-fJ!#Jn+!s2+!t2,9Q2L!s=&S5:!#Jj1fK!s?&;!vH%5;!x915<Q2Q!sK+=Q!#J[0fL!s?&>!vR%5>!vR2?Q2V!sK+@!#JW-fM!s<&A!vU0BQ2Z!sA+C!#JV-fN!s<&DfN!sV,EQ1`!s@+F!sP&O!s6&!$@@$E!#vd%S5H!#y\+Q!#JG-!#vx%O2Q3p!vX/IQ2L!#w<&5J!#y[2R!s?&K!vX&K!|@15LQ2Q!sK+M!#ya2S!s?&N!vX&N!vX2OQ2V!sK+P!#yg/T!#J&2S5QQ2Z!s>&S5R!#ym/U!s<$fU!sS,SQ1`!s=&S5T!sM&V!s6&U!vR&W!#Gt$5V!$'Q+X!#Iq-fX!#Il+!s2+!t2,WQ2L!s=&S5X!$'W2Y!s?&!#Y=%5Y!#4H05ZQ2Q!sK+[!$']2Z!s?&!$W<%5!$W<0S5]Q2V!sK+^!$'c/[!#I[2S5_Q2Z!s>&S5`!$'i/\!s<$f\!sS,aQ1`!s=&S5b!sM&]!s6&!$87$!$>z$g!s+$!$iN$i!s+$j!s+$k!s+$l!s+$!#=3~!#=3W!s+$!$kA&!#9E$4rQ4sQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q4|Q4~Q50Q51Q52Q53Q54Q55Q!#4y$!#4o$58Q59Q5:Q5<Q5=Q5?Q5@Q5BQ5CQ5EQ!}j%!}`%5HQ5IQ5JQ5LQ5MQ5OQ5PQ5QQ5RQ5SQ!zh%!z^%5VQ5WQ5XQ5ZQ5[Q5]Q5^Q5_Q5`Q5aQ!w_%!wU%1!$7241r!$7,H!#HE$20Q4hO3S5dQ1}Q20!$ceA!#GV$!tE$2Q1Jf0!#=c+f0!za$125f0f_O!#@l$!si%!yD~!yD~!yD-O5!uf$`Q4o!|p&`!$7p%O!$E\,@!#@K,>!s7'3S5eeQ5e!#?s$2bf@!#j|0!$6b%!~='!#?m%k!#kK$d!#?j/!#jm2JfA!#B&,5f!ti&!sX$5fO2!#l30JfC!#uR1!#K:0Q2@fB!#kc&!#A4-C!#;y/Q2@fC!#kN5!#?U%!to1Q!#kc&!tt,g!tt0g!tt4Q14fH!sY1h!#4/%i!u#3E!sV&GO!#w}3!#Zt'5h!#7}+5i!#Zd$!sx&!#Z`0!s;&!#Z\3!t0$I!t`1j!t`&k!#8/%k!x22QQ!sI&!#Zh3!st$J!st1l!st&!$9d%5!$9d3Q!sI&!#Zt0!sq$K!sq1n!v|&!#[+/!s<'!#[$/!sd$L!sd1!{C&5o!#[4-!s<'!s^/M!w75!#<E$!#AB$!#CO+M!#CO+5A!#<;$M!#CH1Q2L!s:&!#CB/5D!vz&D!z=2Q!#AF%!#C2/5G!vZ&G!vZ3!#Ad%!#Bz/P!s9%!$:10P!sN2!$9h$hO2fQ!v,-!s:&!sG&R!s3,EfS!#kU%!#I^&T!#I^/T!#I^&2J!s2+!uy/!s:%!#I_2U!#GR%p!v'&p!|s2Q!sH&!$@O2V!s^&q!v5&q!v54!sH%!#I]/W!#I]2Q2Z!s;'!$@O-!#uW$fX!v5/!s:%!sG&Y!s3,EfZ!#CU$!#Eq'[!#Eq/[!#Eq&2J!s2+!v5/!s:%!#Er2\!#CT%r!v5&r!#5s1Q!sH&!#El2]!s^&s!v5&s!v54!sH%!#Ef/^!#Ef2Q2Z!s;'!#E`-_!#E`$_!v5/!s:%!sG&`!s3,EQ1Jfa!#4c;1Jfb!}O/t!#hd/5t!#3u%Q2J!s3,!#4z/t!#4z9fc!s}/u!#4#%v!ve&v!#4u4u!#4u9fd!so/w!so&x!vv&x!#4p4w!#4p6fe!sl/y!#4k7y!#4k6ff!s_/z!#4f%z!#4f/z!#4f0fg!#4a8h!wB1fi!#I}/i!w1,!s2+!z^/i!w/7f!#8n&{!vw&{!vw3f!#8m7f!#9>$S5|!vf&|!z^4k!ve4fl!vU6f!#9#22Jfm!s9$fm!z^/m!vB-f!#93&1p-0!s%%Q!#E9%!s%@!#lV1!$Ek+!s%8zO1S5}O1O1S5~O1S60O1S61O1S62O1S63!wf$!sq/63!s732!s7,|!s+$}!s+$~!y#'64!sP'1O2!$HG1!$FZ'60!sB5!t0'5~!s^=5}!sB/!tN$64Q3{O3Q!$GK&!s$,Q46O2S65!vC&!s/8!#og'!sY&!#om0!s+/!#oy$8O2f4!#oy+f2!sD0:O2f6!s2&<O2O4O4f!sl79O2f5!s2&;O2O4f3!s4&7!s\%!$HicQ!$HdcOO2S66!#KY&!s^@66Q2:Q!$}G'!$Hq\Q!$GyJ20Q4<!#ni&!$G_&49O3Q66!$G_N!ve~!ve&UO2S67!ve'!$LF9>!$LF^!vSL5d!vS6!tu&fO2S68O3Q67!v^e3g!v^C!u~:?O6!$MaJE!#3s$9Q2:Q!$cJ'!vc_!$O~U3fQ!$Oy0!z{[3f!uP'9!#6E':O3Q69!{3~!{3VYO2S6;!{3B@!{3~!{3,!#Y8$!tf&;O2S6<Q4hO3!~v7>O3Q6;!vie!$#4,!vRMXO2S6=!tIc!t>F!{l+!tsO6:!th~!th'5d!th4!sr\!#9\'!u\P8!u\+!xk]g!xkVEO2S6>!w%M!#3=D6<!vjJ!#5#V6<!#5#;!#3c92!}dJ?!s+,20!$-8+!s>&>!}q$!#C:$!$-$$Q!$,{L20Q!#6'$=O3Q6>O3Q!$,p1!$,e1!s$=!$-#F!$]C&s4__x!s@%si2t4__x!sH%ti2u4__x6!s4$ui2v4__x7!s4$vi2w4__x8!s4$wi2x4__x9!s4$xi2y5__x10!s5$yi2z!s5$!$^O$zi2{!s5$!$P^${!s+$Si2|4__p!s:%|i2}4__p!$_6$}!#JfP!$_I-<O2S6?Q2<f<!#MQ0!$_@'2!#Ne'f7O2f=!#NU-!so-=O2f?!sd4Q1Jf4!#Ou,!sq+;O2f>!sq-3hQ2NfBQ2<f>!#\v04\Q!$`}&!t`&6!#^&'f8!tD%!t`8?O2fE!t`8>!t`79O2f@!sq/BQ6?!sc'W!s2,!#dq%Jf:!sl,O!#e3+f!%X_'!sn'!$46&@!tZ+!u=%<fB!$[n'CQ1!{w$D!t3/f!#{T%1BQ1Bf?Q!$Y_%Bf@!tH/O!$Yc>?fAO2fBO2fCO!$4}H!s+q!$dz6s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$S!s+$|!s+$}!$ed$T!#SM%!vJ$MO2Q2<!%4=%f1f8fMfT!%3j$rO1f2f@fGfNfUfpf6f7f=f>fRfSfYfZf\f]f^f_fafcfqO!#ob$!~x%Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!%cU$!#qZ~!#qZ~!#qZ&o!s+$!$gx$7i2~5Hmon!s;%~!s+$!$5a/n0112001020101f0!#t]%!sJ%0!{D,8!{D'Gf!|`'!{<=8Q!%b_$!$-'%!{A$!s7$!$ar=ei302HqpB2130i313H25!s3$1i323H14!s3$2Q1e!$83-c!s3/b!s3/Tg00`7S6@f2Q1S!#tJ+4O!#tJ+2!s7'3S6AeS6BQ6A!%1Ic1}!$Au&SO2!#>^'!%1C9!#4[%SO2!%gV13O6Q1QQ!u5%PQ!tisP!tiLP!ti9N!ti&M!titM!tiLM!ti9W!xu/>!s3/!$j23Gf2!{31g00``Q1=f0!zW/33!%n$%33i343Hx!s3%!#?X$ro").
Qed.

(* ==========================================================================
   8.  The whole call: init -> header -> stored -> trailer -> the stream.
   ========================================================================== *)

(** [flush_pending] for the two-byte zlib header queue. *)
Lemma flush_pending_bw2 :
  forall c1 c2 ts0 cfg status lastf wrap ls st,
  2 <= zs_availout st ->
  flush_pending
    (mkDSt cfg status lastf wrap
       (set_bw {| bw_out := [c1;c2]; bw_buf := 0; bw_valid := 0 |} ts0)
       ls st)
  = mkDSt cfg status lastf wrap (set_bw bw_init ts0) ls
      (setZ_out (zs_out st ++ [c1;c2])
        (setZ_availout (zs_availout st - 2)
          (setZ_totalout (zs_totalout st + 2) st))).
Proof.
  intros c1 c2 ts0 cfg status lastf wrap ls st Hav.
  unfold flush_pending. cbv zeta.
  unfold tr_flush_bits.
  cbn [d_ts d_strm].
  replace (zlen (bw_out (ts_bw (set_bw
             (bw_flush (ts_bw (set_bw {| bw_out := [c1;c2];
                                         bw_buf := 0; bw_valid := 0 |} ts0)))
             (set_bw {| bw_out := [c1;c2];
                        bw_buf := 0; bw_valid := 0 |} ts0)))))
    with 2 by reflexivity.
  destruct (zs_availout st <? 2) eqn:E1; [apply Z.ltb_lt in E1; lia|].
  reflexivity.
Qed.

(** The two-byte zlib header at the level-0 geometry: CMF 0x78, FLG 0x01
    (CINFO 7, level bits 0, FCHECK), and the adler reset. *)
Lemma zlib_header_l0 : forall lastf ls xin xd xo av ti to ad dt,
  ls_strstart ls = 0 ->
  zlib_header (mkDSt zr_g0 INIT_STATE lastf 1 (tr_init ts_new) ls
                 (mkZStrm xin xd xo av ti to ad dt))
  = mkDSt zr_g0 BUSY_STATE lastf 1
      (set_bw {| bw_out := [120; 1]; bw_buf := 0; bw_valid := 0 |}
              (tr_init ts_new)) ls
      (mkZStrm xin xd xo av ti to (adler32_z 0 true []) dt).
Proof.
  intros lastf ls xin xd xo av ti to ad dt Hss0.
  unfold zlib_header. cbv zeta.
  zcbn.
  rewrite Hss0.
  replace (0 =? 0) with true by reflexivity.
  zcbn.
  unfold putShortMSB, bw_put_byte.
  replace (ts_bw (tr_init ts_new)) with bw_init by reflexivity.
  unfold bw_init.
  cbn [bw_out bw_buf bw_valid app ts_bw set_bw].
  unfold setD_status, setD_strm, setD_ts, setZ_adler. zcbn.
  reflexivity.
Qed.

(** The stream, as one function of the input. *)
Definition zr_l0_stream (x : list Z) : list Z :=
  [120; 1] ++ zr_stored_body (zr_body_fuel x) x
           ++ be32 (adler32_z (adler32_z 0 true []) false (map u8 x)).

Theorem zr_deflate_l0_shape : forall x,
  zr_deflate 0 15 x = Some (zr_l0_stream x).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproL0B ()) [] "#1>~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000PS11O1g000nf0!s/$2DS12g002`S13g003>S14f0O1O2g00b9f1O1Q!sH$8mS15Q15Q14f!sk%9JS16g005oS17g006MS18g009gS19g0072S1:O1O1S1;O1S1<g00:LS1=f1O1O2O2Q17Q19Q18Q!sN'>O1S1?!tJ$;aS1@g00``S1A!sP$8!s%'!sS&BO1S1CO1S1D!tc&!sy,!sI&EO2!ss$cOf2!u?$!sF$:O1Q1=f2!u\&4XS1Fg0052S1Gg005RS1HQ1DQ13O2S1I!sK$7WS1JQ!sF$81S1KQ1IO3g008QS1LQ1GQ1K!s+$2!ty'>!tP%M!vQ$@Q!vZ&!v`'5!v`$<>S1N!s5&!u0'!uy$OO1S1PO2S1QO2Q!sJ4!up$RO1S1SO2S1T!sJ48Q!si%UO1S1VO2S1WO2Q1MO2Q1?O2!tx$1f0Q13!s1%Q!ug&DO2S1X!w^-9!vl/YO1!s/%ZQ1?n010!s#$20000!s41O2O2i201bpB0120Q1F!t5$XO2Q!vc$!vK$XO3Q!vY3!vL:6O1!uW&!s0$P!yS%!s7,!u|$[!s:1!ul$\!ul9!u65O2O2!t{%g00<^S1]Q11g00=<S1^!ww,=YS1_Q1E!tR$S1`O2S1a!v^$!u3@f0O2Q!to%!t`2?!vI%11z!tL$1Q!tG$Q!tB+Q!t=&!uX$bO2!t:E!sb&!s0$`O2O2S1c!tN%!tI7!tDA!vb$d!tD?c!t=/bO2S1eO2!t=%!t88g00>6S1f!t7+`!w-%>WS1gg00?7S1hO1Q10Q1h!w9$?cS1iQ11f1O2S1jg00@AS1kQ!#4x%@_S1lg00ACS1m!s;'AnS1ng00BMS1oQ1og00BmS1pg00CMS1qQ!sQ&Q1nQ!sG$Q!sB$D1S1r!t^%D\S1s!um$!~b$tg00E?S1ug00EfS1v!sA$:O2S1wO4g00FIS1xO7S1yg00FiS1zQ1oO1Q1yO8g00GK!tA,pO2S1{g00Gmf0f2!|'%g00H_S1|O!|0&g00I?f0f!{O$|O3dg00Ik!t_%f1O3O4S1}i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!wP$5S1~!xE'3f0O2S20!s3&1O2pB1000pB1125S2!|B$!{/%5O2i267__arith!s~$6g00deS22!{~+23g00KOS24Q13Q1EO2S25!t'%!sG&6Q!sB&`O2S27!t=+000S28!sQ'!s_$9g00eMS2:g00eiS2;!t5%f1O3pB0000i272Ha!uK$7S2<Q29Q2:!si'!t-$=!uE-7S2>Q1gQ!y|2JJS2?!wg&!yr%Q!y=9Q!y8$Q!y$$JhS2@g00fMS2A!s<$!yI%!u-$Bg00g0S2CQ1OO1O3S2DO4Q1xO7Q1{Q1}!w{%!wo%!wf%Q27f0!vq%i286__sat!s6%8i29!s6%1!s6$9O4!uW'aO2Q!|]%!}9%Q23Q28Q2<Q2>g00KkS2EQ14f8!|{$f7O3Q2=!sc'!}q$9!#30'!vE%g00L\S2F!sB/g00M=S2G!z[$!}l%3O3S2HO1S2I!s<'4f:O1!~u$6!sI$^!s9+`!#<v%MVS2J!s<1O3!tE+N6S2K!sD/Q27g00N]S2L!u%&!sd%;!sF&S2MO2Q24Q2M!u93O8S2N!sR/!z0$!u-$2S2OQ2L!s7&!sx%<!sx+PO2Q12Q2P!sQ$!sx/_S2Q!sR/Q2H!up'!u`$=!sj+R!v=$!s`+PES2S!sH/!s`,!tL%>!s`+T!s5&!sd'!t%&!sG,U!s\,?!s;+V!tS$~Q!}`'AO1f@O2!yb':1r!s1$:i2;1q!s1$;i2<2H4!s2$<i2=2H!zC%=i2>2H!s`%>i2?2H!z0%?i2@2H!zL%@!zR%!zH%i2A!zX%!sZ%A!z>/Q!~r&SO2S2WQ!~b,!s7$X!~b'bO2S2Y!~b1Z!}}&!~M&S!~M,!~G'[!~G1!sk$\!~G1]Q!{b%!ye%f9!{b5;!{b2Q!{]%!yJ,!{B-<!{B5!xx'O2Q2P!{1,Q!{+%!y>,7Q!{#2!yA,^!{#&^!tV2N!yF1!zo/T!z`&T!z`0Q!z[%>!z[:!yC,_!z[-Q!zV%?!zV:@!s[+`!s5&!zV2!sG,a!s\,A!s;+b!tN$!#6k0Q!#6fQQ2@Q!#6\$2BQ2CQ1R!#6L$c!#6LCY!#6L&!{c%!{^%!{X%!{R%!{L%!{F%!{@5!{6%i2B!{F%!s}%Bi2C!s6%!|J%C!#70+e!#70'7O1Q1d!{p1WQ2ZQ2[Q!zS+!yz$bf:O3S2dQ2\!zV0!yQ$b!xK,S2e!s]&!yk%f;O3S2f!{5,2R!sQ,g!{+&!yT,!{+-!y6$!{+'2UO2!yf$!zx2!y[,!zx/V!zi&V!zi7!yY,!zi/`!zi&`!zi7@O!zi9!yV'!zf5AO!zf9B!z0+h!s5&!zf2!sG,i!s\,C!s;+j!s;$!vS$D!w@&Q!#;3+b!#;3%kO1S2l!vi,E!vi,b!t6&E!w~+!t2&!s7,!w%2!s?'Q2Y!~{3F!sA&S2m!w8&m!x{0!w8&!sM'!w2$b!#:w%n!wC'b!ss&G!ss+o!wR&o!wR7!sM'Q2k!wR0H!s>'!wR4H!sX4!t?%I!t?+p!s5&!wR2!sG,q!s\,J!s;+!~U%!#:j+LO1fK!#:j+D2r!~4%Di2E2q!s2%Ei2F3H1!s3%Fi2G2H!}u%Gi2H2H!~/%Hi2I2H7!s2$Ii2J2H!~w%J!s+$!~}&i2K2H5!s2$K!s+$!#31:!~}&!s+$B!s+$Ci2L!~y%!sf%Li2M!s6%!t6%M!~o=dQ2eQ2fQ2g!#;y&VO2S2s!#;y,!s7$t!#;y&dO2S2u!vu%!~U'v!#;y0V!#;y4w!#;y0!sk$x!sk+!sI$y!{m&!~,,!#3B,@O!#3B-aO2!~?$!{?2!~4,!#3B-!zf&2b!#3B6!~5,!#3B-h!zn&h!zn7!~/'!#3B2!~2'!zn5CO!#3B8D!s>&S2z!s5&!zn2!sG'!sY,E!s8/!vM$!}B,!~~-GO!~~4!|u'O2Q2o!vY4!};,!~r4!||'S2{!vh&{!~r7!}K,!~g/p!vh&p!vh7!}E'!~X3!}H'!vh5JO!~X9K!tr+|!s5&!vh2!sG'!sY,L!s8-!#>frU!#>f$}!#>fCu!#>f/D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#39/!s+$!#33S!s+$L!s+$Mi2N!#3/$!#4K$Ni2O!s6%!#4g$O!#?J+!ve$!#?E$!y[%!#OB+d!#OB$xQ!#OB3d!xb/!#?z?=!wU$f<O3!#?w2>!wo&!so,E!s=+`f=!#H$-2_!sK,sQ2vQ2wQ!#3^'!~I,!#3^,!~'$!#3^'iO2!~[$!|'2!~P,!#3^-j!{t&j!#3^6!~Q,!#3^-z!{t&z!{t7!~K+!#3^1!~Q,!{t3EO!#3^8F!sX+!s2$!{q2!sD,1!#=?-!#3[/!~',!#3[,I!vJ,bQ2qO2!~=$!vJ2!~2,!#3O-r!vJ&r!#3@6!~3,!#3@-|!vJ&|!vJ7!~,+!#3@1!~3,!vJ3LO!#3@8M!sX+!s2$!vJ2!sD,!sV'N!s8/!vJ$OO!{O%!#C=,d!#C=%~O1!v],P!v],d!t,&PO!|],J!s71!vu2!s?'Q2u!#7F2Q!sA&S30!w+%30!}/2N!sM/!v~$!to$2!w4'd!sp&R!sp+1!wC%31!wC7!sM'Q2~!wC0S!s>'!wC4S!sX4!t?%T!sX+!s2$!wC2!sD,!sV'U!s8-!s%-g00R;S32Q1hg00R[g00SGS33!sA%UBS34!s1&kS35Q!s%'g00VJS36O1O1S37O1S38O1O2Q!s`$Q!s[$Q38!s737!s735Q!sj$2!s6'6O2O3!s$%g00XQO2!#9W&O3!#a-,Y=S39!sW$!s+$!#h8$4O2f2!#9v&O4f!s>'3O2S3:O4!#:1+l!#:18!s=:!#:_A1uQ!#aZ,!#gg&!s[E!#h\%!#q^%2S3;!sk&O8!sm,!txtc!tx]8!tx+<!tx~!tx+}!tx]YO2S3=!tsMy!t2J!#gN$MO2S3>Q1ug00[nS3?!|/%^NS3@!zR$?!s+91wQ3;O3Q3<O3Q3=O3Q3>O3!s|'?O2S3AO3Q3AO3!u1+!s$%!#A;:!#m%$i2P4__x!#qa$Pi2Q4__x3!s4$Qi2R4__x!sP%RQ1!~Z-!#>8&f!#4R,!#>|%f4!s9,!#@$%f6!s9+!s6%3!#5=$!#u%6f4f5O2f6O2f7O!#sY61!#Ln'!s+2125!s+$P!s+$Q!s+$Rf0f2f9f@Q14fWO1fHfIfNfVO!#BE$6i2S2r!#cu$Si2T2q!s2%Ti2U3H1!#DL$Ui2V3H1!#OH$Vi2W3H1!#[P$Wi2X3H1!vo%Xi2Y3H1!w&%Y!s+$!#E-%i2Z3H1!t$%Z!s+$!#E;:!#E5-!#EG$!#E;:!#E/;!s+$N!s+$Oi2[!#E'$!#Ec$[i2\7!#mi$!#F|$\!s+$!#^F%i2]1!tZ%]Q1Wg00`7S3BQ!#w[&V!#H{c1u!zm'VO2!#HpCt!#Hp&O3O6Q1TQ!tZ-S!tZnS!tZFX!tZ1Q!tZ/P!tZnP!tZF6!tZ1Xf0O6!w|'I!s3/!|m%AQ!$/P$3!$0M$S3CeQ3CQ1Fg00gNS3Dg00h0S3EO1g00iMS3FQ3Eg00ioS3Gg00kLQ13!s%$!$/l&D!$+Z&!s%GYO1S3H!$+s$!s$3S3IO1S3JO1S3K!$1e0!s%;C!s^%L!su9M!th&!sy%NO1S3OQ1DQ3KQ3MQ1<Q17Q!tB%PQ3O!s%$P!tF'9!tLF;!tE7!s$'!$/h0!s`29Q!u&9!vz'3Q13OE!si1!t<+g00X3S3Q!s<$!$0f$3R!wV'g00ll!yT$Gg00nGS3S!s4%f0Q1Kg00ocS3T!s6'Q!s1-1KQ1|i2^1cn0112^00031000!$/K&S3UQ1K!sB;V!sB0!s?&!s'$S3Wg010HS3X!tX%!#9,&!tQ5!s1'!s9/V!tC>Y!u-%!sE;Z!sB>[!t~<!wD$!ts;!th/Y!t,>\!thA]!tLY1KQ!t$$!s};^!uKa!s-+U!u4A_!sEA`!sEAa!ur]`!s}>b!x?e_!t,>c!uKAd!uK]c!s}>e!x?bV!u+Af!sEAg!uK]f!s}>h!s}RZ!sVR\!sVR`!sVRc!sVRf!sVRY!sVR_!sVF3W!sb9U!sb<S3i!sY6|!yH3!sY1j!sY$3!sE+!$C_&!s4W1!s4~!s4~!s41S3ki2_1xpB012_!vf$!#Md$_O2Q1GQ3SQ3iQ!#;`A3b!}^Al!}^]b!s}>m!s}Y3d!t|An!t|]d!s}>o!t|Ze!t|Ap!t|]e!s}>q!t|Zg!t|Ar!t|]g!s}>s!t|Zh!t|At!t|]h!s}>u!t|ZZ!t|Av!s}@3k!sB+!#43~!#43Yw!#4->jQ!#HhL!s1=^!vY>x!sB>y!sB>z!sB<!wR<S3{!#QQ+!xY<T!s9<3]!xtA|!sEA}!sB>~!sa?!{q]~!szr!vC7|!uM=40!v0@41!ulx!s}$!ulw1KQ40!uE>2!uEy2!x3~!x;3]!uU>3!x;A4!sEA5!v;y5!xZ~4!uE>6!uEy6!xZ~!t2'3!uM>7!x3A8!uly8!x3~7!uE>9!uEy9!x3~!s-0^!wtA:!sEA;!sEA<!v;y<!xZ~;!uE>=!uEy=!xZ~!t2':!uM>>!x3A?!uly?!x3~>!uE>@!uEy@!x3~!s-$x!wlAA!sEAB!ulyB!x3~A!uE>C!uEyC!x3{y!wdAD!uEyD!uEsz!tvb3{!#:CXa!v]AE!sEAF!sEAG!wCyG!ybz1KQ!uH$!uE;H!uEyH!uEz!t2/E!uM>I!x3AJ!ulyJ!x3~I!uE>K!uEyK!x3~!uU2!#w-1!uU1L!x;AM!sEAN!v;yN!xZ~M!uE>O!uEyO!xZ~!t2'L!uM>P!x3AQ!ulyQ!x3~P!uE>R!uEyR!x3~!s-$l!wlAS!sEAT!ulyT!x3~S!uE>U!uEyU!x3~!sA'l!uM>!$'+@4W!ulyW!x3~!$6s=4X!uEyX!x3~!s-$m!wlA!$9B@4Z!ulyZ!x3~!$:>=4[!uEy[!x3~!sA'm!uM>!$<e@4]!uly]!x3~!$>,=4^!uEy^!x3~!s-$n!wlA!$?E@4`!uly`!x3~!$??=4a!uEya!x3~!sA'n!uM>!$4a@4c!ulyc!x3~!$6%=4d!uEyd!x3~!s-$o!wlA!$5r@4f!ulyf!x3~!$7:=4g!uEyg!x3~!sA'o!uM>!$7'@4i!ulyi!x3~!$8K=4j!uEyj!x3~!s-$p!wlAk!sEAl!ulyl!x3~k!uE>m!uEym!x3~!sA'p!uM>!#A-Ao!ulyo!x3~!#>@>p!uEyp!x3~!s-$q!wlA!sEBr!ulyr!x3~q!uE>s!uEys!x3~!sA'!uM?t!x3Au!ulyu!x3~t!uE>v!uEyv!x3~!s-$!|Z@S4w!sEAx!ulyx!x3~w!uE>y!uEyy!x3~!sA'!#4k<S4!$%$?S4{!uly{!x3~!$Qk<S4|!uEy|!x3~!s-$!#8U?S4}!sEA!$RWx4~!x3~!$Tv=50!uEx50!x3~!sA'!#<f<S5!$TW?S5!$RWx52!x3}5!$Uz<S53!uEy3!x3~!s-$!#@H@5!$TO@5!$TOx5!$TO}5!$TO=5!$TOx5!$TO~!$TO%3!#C6=5!$TO@5!$TOx5!$TO}5!$TO=5!$TOx5!$TO~!s-$!#JC?S5!$TG@5;!uly;!x3~!$QY=5!$VGx5<!x3~!sA'!#NT<S5!$VO?S5>!uly>!x3~!$Wr<S5!$VGx5?!x3~!s-$!#R>?S5!$VO?S5A!ulyA!x3~!$Wr<S5!$VGx5B!x3~!sA'!#VO<S5!$VO?S5!$TOx5D!x3~!$Wr<S5E!uEyE!x3~!s-$!$2u?S5!$U?@5!$U?x5!$U?}5!$U?=5!$U?x5!$U?~!$U?%3!$7-<S5!$U?@5!$U?x5!$U?}5!$U?=5K!uEy!szs3}!tvn~!sVQ!%&j1!sVE2!sVR5!sVR6!sVR8!sVR9!sVR<!sVR=!sVR?!sVR@!sVRB!sVRC!sVRD!z^Rz!t-RG!sVRH!sVRJ!sVRK!sVRN!sVRO!sVRQ!sVRR!sVRT!sVRU!sVRW!sVRX!sVR!%V?Q4!%aRQ4!%`\Q4!%`5Q4!%WGQ4!%_HQ4!%WwQ4!%^'Q4!%XOQ4!%\fQ!$9b1!sVEj!sVR!%SfQ4!%S?Q4!%QqQ4!%QJQ4!%O|Q4!%OUQ4!%N/Q4v!sVRx!sVRy!sVR{!sVR|!sVR!#BnQ!#sP1!sVE!#BnQ!#oK1!sVE!#CFQ5!#CFQ5!#CFQ5!#CFQ!#e'1!sVE!#CvQ!#`~1!sVE!#CvQ!#\y1!sVE!#CvQ5!#CFQ!#W,1!sVE!#CFQ5!#CFQ5!#CFQ5!#CFQ!%U'1!sVD!%PN1!sVE4!sVR7!sVR!{fR4!{6R4!z^R3!#7FRF!sVRI!sVRM!sVRP!sVRS!sVRV!sVR!%s7Q4!%uwQ4_!sVR!%|yQ4!%{+Q4!%y7Q!$Py1!sVE!%n`Q4!%l;Q4!%inQ!$>U1!sVE!#SfR!#56Q5!#[vQ5!#56Q5!#56Q!#zw1!sVE!#Z>Q5!#YfQ5!#Y6Q5!#56Q5!#56Q3!#F-R!#DNQ4!wFR3!#IFR!#?VQ!%5L1!sV33w!sB+!%q`~!%q`W!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4~!s4C!s4~!s4~!s4~!s4~!s4~!s4P!&@i7!&@`%3!sC7!se-1!&Q&/1!t%01!t%7!s2=!&f4$!sDA3Q13g011dS5LQ1g!&ls%3Q13O3O=g013A!t;@G!s+'Gg014^S5M!s:&5Mf0g015DS5Ng015jS5Og016PS5P!uI+!#SP1|!&T|$!sE/!s?$!s{0Q5OQ3T!s1%!s-~!s-@5P!s%%!tx,!u=,00S5QQ5QQ5O!sE;RQ5R!sE>SQ5S!sE>TQ5T!sE11000!s'$00S5UQ5U!sE>VQ5V!sE>WQ5W!sE>XQ5X!sE>YQ5Y!sE>ZQ5Z!sE>[Q5[!sE>\Q5\!sE>]Q5]!sE>^Q5^!sE<!xG,^!s1,]!s1,\!s1,[!s1,Z!s1,Y!s1,X!s1,W!s1,V!s1,U!s1,T!s1,S!s1,R!s1,Q!z13N!y+9!yE<!s?c!vC/!s?~!s?~!s?~!s?1!s<&!s@$Q1K!#4z9!s9-201!#bN%!&b}1!#7I0E!#7R-!s803OO?g0176S5_!#7c+!s-3!s]+!&Q:&EO8O7O2O2Q1JQ3DQ3EO1Q!&|D%18Ug01::S5`!sW'O2S5aO2S5bg01;K!sq&3HO1S5cQ1DQ5cg01<kO5S5dO3S5edQ5eQ1L!t&+5b!s1+!t@%10!tj$O1S5f!sA%Q5ff0g01>?S5gQ5fg01?^S5hg01A=S5ig01BZS5jg01D;S5k!&~v+7!+-o$1E`S5lf7g01G?S5m!+1e$!'}M$!&VW$5fg00]QS5nf1g01H]S5oO2Q3F!t]'g01J>S5pQ!sd&1O2Q1z!t{/q!+&>0S5rQ5qi2`4codei2a2s!#=a$_00022012`12a00!sK$b2s0n1!sD+1112b00!tM1K\S5sf6!u0$3i2c1o!xy$cQ1F!vB$jQ!up/5!wb%tQ5lf5Q5mQ5aO1S5u!ug$!wy%v!xS&EQ3GQ5`g01M4S5wQ!&}4-1NVS5xg01P3S5y!s8$QOS5z!su&{Q5_f5!ym45t!#>{'RkS5|!s4$|!sE'O3S5}g01TMS5~O8O7Q5v!+/@$!tY'Q!tT0Q5xQ5yO1Q!t=%6!{+5!uk'!v;$S6!|F&Q5}Q!t/&3EQ1JQ5fQ!yV$Q5hQ5if0O2Q!wk$!w]8!wB,Q5s!y_%O3i2d1d!w=$dQ60Q11Q5{g01UlS61!+$e&1WIS62Q1Hg01WfS63Q5iO2Q1HQ5i!'FV%S64O!+27,64!+272!tz-1GQ5g!{e$YBS65g01ZaS66!vG?f2Q5_f:!vF3f3!v63S67O2S68!t3%g01\DS69Q5nQ5wg01\bS6:O2S6;g01^FS6<!sA$i!uG$S6=O1S6>O2Q!sg'Q5n!t2$O2Q!tw$^dS6?Q67!|q&gQ!sg%14g01`DS6@g01acS6Ag01c>S6Bg01dZS6CQ5i!s]$S6D!',A,O2!&^c$!t7$g01f@S6EQ5mg01gcS6FQ6DO1S6G!sU+!tT%iHS6HQ6CQ3Q!vD%6GO2!~t$jaS6I!t:$GO2!}t1!u#'9Q!v-%!u&$lES6JQ5mQ!te'!t4$g01mbS6Kg01n?S6LQ5iO1Q6LQ3R!zM%MO2Q!vF%5Q6?Q6DO2Q!tF&D!tF3!s4-!#IU$!sB,!s4@!{/L:!{/%!{&$!+9]&6=O2S6N!zO'|Q6=O3S6O!zR'|!zR8!v;$;Q6<!#6L$!uT$!zUA3Q5_f;!zU44!zU5P!yI+5n!sF$O2S6Q!v_'P!yg4Q6@Q6AQ6BQ!yS&PO2S6R!yS;Q!yN$Q6FQ6RO1S6S!yI/Q!yD2SO2!ww,S!y?EQ!y:&R!tJ-Q!xs%!vI/?Q6R!s~,R!xw]!xiL;!xi7!x2&Q1|!zk%T!#4G/T!#4GD!xfF4Q5_f<!xf45!xf5U!xf/5!xf&V!vN'U!xfEUO2S6W!xfFWO1S6X!xf?X!xf/X!xfMW!xf6!v}&!u?'W!t#,W!xgAS6Y!xjh<!xL%Z!xm'g01o[!xo$!&67$1Q11Q2L!xi&5nf!+B`%KO3!'\O'f2f1O3O1S6[!'LP&!s@'1f0O3O1!se,2f1!se&!sQ%S6\Q6[!sF,3!+=>$!sF+g00_!sm%2f0n2!#K7'1!v2$000i2e1y!u2$e!#V`,1Q6\pB1!s;$112_f0!yl&F!sE$!#>V&!ut&]!{B&1f5Q6]O3S6^eQ6^!sQ$!'FD11j!'XAC!'FV>3>Q1uQ1w!'FN%S6_!'S,&g00Zc!'U/Uwg00[GQ1t!'R>&6!'R:B!s]$2Q1Mf0O2S6`!wq'Q1!'[h$]4!'PP4f0f7f:O!'yr'f5heq_!'M~$fO!t,%]O4!#3$,Q!#3$I?!#3$?5Q5_f=!#3$36!#3$4a!~bEaO2S6b!~bFbO1S6c!~b?c!~b/c!~bMb!~bEb!t#,b!#8KN!~QL=!#8=31!vL,!w?&!s$%S6dO2S6e!y8%Q13Q6dO3S6f!#8s%5n!wN%O2S6gO2S6h!#>i,gO3S6i!#9E&M!#95/M!y3C!x3<!yC?8Q5_f@!yC49!yC3O2S6j!xu2S6k!xx7jO1S6l!xx?l!xx/l!ww3S6m!x{=j!tP-!#6T&!xu+jO2S6n!t#'!s4$o!x{?!xmL@!#5J$p!xp,]!wO@kQ!u:'f0Q6nQ!tU\!tA-6eQ6f!xp$!yl$11!xp;f0!wf+q!wf6!x|+5i!x|49Q5_fA!x|4:!#3A4rO1S6sO1S6t!xV13Gg0207S6uQ6sO1g021TS6v!s3$!xp'g0234S6w!s;%6B!s-%5z!s6&tO7!y5,s!y50100S6x!sB'rO2S6y!sE1!xBLA!xB%z!w#&1Q6hQ6i!#HuB<f0!#5V7!vt?:Q5_fB!vt4;!vt5{O1S6|O1S6}!vt3Q6uQ6|O1Q6v!s-%!|\+w!s>&B!s-%5z!s6&}!ve/|!ve3!s?'{!s?4!v_KB!#G%6;!#4b/;!#4bD9f0!#4g'!'|a$!zz$!~3+!vw?;Q5_fC!vw4<!vw5~!#G2,Q6vQ1GQ3E!#3c%5wQ5wO2S70!tT$!#`K&3O2S71O2g024RS72g0265S73Q!ss$6~!#4c174O1S75!sq$Q!#76;Fg027WS76Q74O1O1S77!#<J2!#6,377!#Si$29:S78Q5i!s8$!#3I1!uS+75g02:]S79!tVC<?S7:!tV+;!tVE;O2O2Q!tQ&;!tQ4!s?&4!s?3!#<ogC!z'671!z'/71!z'F!zT$!z+'D!z+-S7<!z/F<Q5_fD!z/4=!z/1S7=O7S7>O2S7?!z5970f0O2Q72Q73Q!sP%@Q7>!yj3AO1S7B!yjCQ76Q7A!x5%C!x5EC!x5/C!y`>BQ!y[BQ7:!tG+D!tGED!tG/D!yV;A!yVxD!xS%E!yY30O2S7F!#Ba+70O3S7G!#ZLD!y_/E!#4eP=Q5_fE!y\4>!y\3HO7S7I!#4h9f0!#A1$!yY&IO2Q7I!yV3JO1S7K!yVHJ!x5%L!x5EL!x5/L!yV>K!yVH!tG&M!tGEM!tG/M!yV;J!yVxE!yV%N!#D0-!#k$'73!xU-g02=bS7OQ5LQ3!+-e$!'oJ-!}W+S7P!sF-:!xw,O3O3S7Q!#JE%3!#J}'2f<Q!#3`$R!#kJ2!w%%70!w2>!#pw%!w%A!sM&!w,,!s7'!yo1!xR,5w!xR$S7S!xUCI!uj%T!xUET!xU/T!tJ4!s?&I!#DF37U!xJL!x6+d!x6=Q7Og02?>S7V!wI,S7Wf<g02@^S7Xg02B>S7YQ11Q5pQ7=O1Q7QO3Q5kQ1@Q6E!s9$S7ZQ1EO2g02B[S7[Q15g02D@S7\!sY%1EO2Q7=O2!s$$7S7]!xMS!xJ,!vt;!#wC%!vZ$f0!vr5!vYZg02EcS7^Q7VQ7^!u&J!t|%!xn<!wQ8Wf=Q7XQ!w2%!#67&7QO3S7_!w5%f>!vg&[Q1!#]M$EO2S7`Q7H!vx,a!yq/a!#3H4U!s72!u}F!#Ud07V!{M%b!#^\&Q13Q7b!#@$%1!#Nw;!vF,q!v0L>!v0$!uu'?!uu+7`Q5_fF!#9V3?!#9V2c!v7,dO2O2S7e!v:'dO2S7f!#8$7!~ID!#;A>>Q7cO7S7g!vE%h!zv2S7i!~o6h!tk%j!tk'h!~r;g!~r5k!x@L!#8>0F!~L%l!#P+O!{T-f0!{BN?!x80@!x82G!x84@!x83m!x8%S7nO7S7o!{L/o!#=79!x5`?Q7mO7S7p!x5%q!x54r!x56q!tq%s!th'q!x5;p!x53!x2ZG!x2%tO!#q]4!uj$5ig02G@!u$%u!s;&73Q6:!#J2&v!#K#+|Q7v!#K#+!xo=3Dg02H_S7wg02I?S7xQ3EO2S7yQ5gQ1GQ3DQ7yO1S7zQ62!s%$!wG+J!xv0A!xv2H!xv4A!xv3{!xv'|!#6a/<Q5ng02JcS7}!+^`$!wm&~!#_'%3FQ7yg02LGS80Q!#ai'!zg4@Q7|O7S81O2S82O2S83Q1z!uF%84!w{1Q7wQ!us$!#^D$7xQ5gf!{z'!#FD$!#Y7'!sN$f1f0f0Q72Q6:f0O2S85Q85i2g2bs!x\$g0004!t0%00S86!uZ+!y}/86O2Q86!yp1O2S87Q!#@D'!#ZT'!tU+!xy$MgO2g02ONS88g02PmQ6BQ86O1S89!t$'!#HM%!yV&Q6!w$%!sn1RK!sn$So!z+$1!yl$}g02UNQ6uQ!t&$W0!x;,!x1$89O4!t0$S8!|w$zQ8!$7x$8;!u[&g02XUQ13g02Z8!s-%[_!sa$;!xd%Q8;!|728:O2Q8:!w^2!v;0!|l1001O1S8<!vx-!}}38<!t:$!#3B%>!sG&8<!s:,KQ6wQ8<!sh-5o!sG$g02]DS8=!sC$!ty1!s4?Q!x%+!t=,6!t=36!t=2!xt$=!s>$!xy1!s44!yn,10001S8>i2h1pi2i2san200112h00012112g12iS8?!t^41!t^/!#\1/8@!ta'1!ta&1!usAS8Ai2j2s1!$9z$j0!$9z%h!#7ah@Q7{O7S8BO!xY$!#V-2S8D!xb6CO!~K$E!#4k$!#4w%!#4o75mQ!sz'!#4,/Q7}!{;$C!s@-O2Q69Q!#6x'6v!sE$!#6}'O2S8F!#4I$Q!#4D$!tV%Q!#3p/000Q!wW6C!y73C!y72C!wT&C!y7@1S8G!wN5!sI3H!v6A!+_1$!v'%7~!ul/6!$+u$2!u\1B!ur%I!u_HB!u_+!z$,B!uR&B!uRCJ!uR@!zK$K!}C2!#<kJH!#4l$L!#pA2!#<$>!vb/f0Q83Q!#9K38?Q8A!|$6!tvN!tbO!#:b,Q82Q8>!~o7!}M,!xx4f0Q!x6:!wBE!uGX!#yZ%g02^kS8MQ5`!#47'N!#@[-8N!#@[F!uu/1GQ7yf0g02`IS8O!#>d=A!#@U/B!#NH$8P!#@X+I!#@X3B!#@X18QO!#Kb&8RO2S8S!tN%!uQ%aoS8T!uQ$g02cPS8UO2S8Vg02e6S8W!|S$R!{~%!sY$Q!sT,fZS8XO2S8Yg02h7S8Z!sT'g02iZS8[!#A@$k;S8\Q!v_&O1S8]Q8Sg02lYS8^!sY-n=S8_!s6'!wd+301!#:tB!xL2!ypC!#8?\AQ8QO7S8!u>&aO!#YwB8!#S+$!#89Ga!#89=a!#89@a!#89/!#5X%!wx,MQ6u!sK$S8bO1S8c!#7d$!z7%8aO2S8d!xO0!sM%eQ8UO2Q!xs&a!xs0eQ8XO2Q!xa&aO2Q!x\$Q8\Q8cO1Q8dQ!xJ&!sB$_!s1'!xE-!s#$!#6D0!s4?!#:K21!#7j8a!#:K2a!#:K1a!#7w%a!#7w@!#:HB!~-7!vp'`O2S8f!vL&8V!v`'`!v`+8Y!vX'`!vX,]Q8f!vS'`!vS,`!vS_!{r:!#5sY!#:40I!#:4$g!#6/'7FQ!#l\Bf!#8U1!#5Q>B!#5Q/C!#O$1J!#5N3C!#5N2h!#5N&O2!~r~BQ8hO7S8i!~r%j!~rEj!~rMj!~r>j!~rAj!~rGjO1S8kO1S8l!~r0jO2S8m!~r1!sM$n!~r0j!~r0n!~r0j!~r0lO1Q8m!{E'j!{E,j!~r~!~r'j!~r3j!~r2j!~r&j!~rn!vh&i!z;<!};hJO!#}b,g02oa!|W&7WfA!#>[,7QQ8PQ13!|L$}Q5~g031>Q!#kV/8o!#eV$g032U!$1J$Q!$Ec$!$Dw5!+vd-2O2f1Q3:O4S8p!$E6`!+p&/g00\Q!s1$!+dw$<O2Q3;O3S8qO3S8rQ3AO3Q1uQ!+ps%<Q2BO3S8s!+s,O8rQ1uQ!s[+!$EUB!s+$P!s+$Q!v=-2!+oN%0Q16Q1<f!vo$tO!+oL&@f2Q!,nB$!sQ%f1!sN&2O2S8u!sI%!#k/$!+ot,!+ob1f0!$Iq+!xg$Q1=!,'u$!s6$fHO!+o#$6O?g034:S8vg034TS8wQ8wQ8vQ61Q61Q!s=$5oS8xQ8x!$M4%7y!#74@DQ5_fL!yf/1@fE!#Ef%y!yp/!$@1$g037NS8z!{w%g037nS8{!t+7f2f1f0O7O4S8|O3!t^'^Q6Af2O1Q7VO3S8}!$O+&!{b&6J!$8L$!#x6&S8~!sH1g039RS90!sM$!#oS/g03;1S9!x%&g03;MS92fLO4O3!tN+!|r+p!sg-7Qg03<dS93g03>=S9!,Ek$L!,$0$!s`'1Q6E!tk%@Q8y!,,{&<Q1=fL!w|%!s]$O2O2!s[-g03?TS95!s`$5~O3S96!s=%A7S97f0!u/$BJS98f1Q5_fN!wS2G!#;h$!wP12Q98f2f3O2S99!$M--i2k1A!ym$k!#;m%!s$&i2l3st'!{G$lO2i2m3ls!#3g$mO2i2n3t!s5&nO2Q8vQ!ys4Q!ynOEQ5_fM!uA2F!yn%9:!yn5Q!y:'!y$%!xd3Q!x_7Q!xZ'Q92fM!xUGQ93Q94fMO1fM!xK=9:!xK0M!xK'M!xK/!x4$Q!x/%Q!x&'O!ug2H!ug&;!ug1S9<O2Q!x#1!wz7!ws'!wl'!we%!#B]/!#BUKCQ5_fK!tn2D!yr7!#B6=!#:]JK!#:]$f0!yY_GQ9<O7O2S9=!y4dO!y4NOO1fO!y4>;!y40O!y4'O!y4DQ!wD2J!~8:!y-T!w%\HQ5_fP!te2I!zs&>!y-7!#8G%Q!#8B93!#8B&!#8?13O!#8?$!x+YP!x+NPO1fP!x+>>!x+0P!x+'P!x+DR!vE2K!vE&?!~:3@!x2V!~2<9=!}BcO!}B+!y6UJQ9@!xfH5!xf:5!xf`R!xfNRO1fR!xf>?!xf0R!xf'R!xfDT!xf2M!}lc!wKSKQ5_fS!tT2L!z<&A!}[5S9B!wvD6f2!wv86!wv`S!wvNSO1fS!wv>A!wv0S!wv'S!wvDU!vH2N!vH&C!}^3D!w|N!}V=B!}VcS!#;r+!y$KMQ9D!}MH8f4!xU88!xU`U!xUNUO1fU!xU>C!xU0U!xU'U!xUDW!xU2P!}M6S9E!xRH!w=JNQ5_fV!tF2O!yu&F!#;tU9f5f1!we69!we-1!#M2/1!#M2/9G!x%51!x%@V!x%;1!x%5VO1fV!x%61!x%&F!x%0V!x%'VO!#Lq2Q95!s[$5~O3!x86X!vp2Q!x88H!#Lb&4!,DE3!x>2Q!#GFWOQ9E!#FyfW!~,+!yhFPQ9H!y@H;f7f3!y@6<!y@<4!y@/!y=54!y=@Y!y=;4!y=5YO1fY!y=6!tO$@Q1@fR!x?&!yD-Y!yD'Y!yD84!yD=[!yD2T!yD8I!yD'7!yDD!vm/=!vm<5!vmA5!vm@Z!vm;5!vm5ZO1fZ!vm65!vm+S!vm5Z!vm'Z!vm85!#Vy'J!vp6\!vp2U!#Vo=8!vmA!}1YSQ9I!}1g[!}10!x?$?!x?<8!x?A8!x?@]!x?;8!x?5]O1f]!x?68!x?+V!x?5]!x?']!x?88!|-=_!x<2X!|-8K!x?';!x?B!vV49!vVA9!vV@^!vV;9!vV5^O1f^!vV69!vV+W!vV5^!vV'^!vV89!vV=`!vV2Y!{l><!vS?!{jYWQ9K!{jg_!{j/!w}-;!w}A<!w}@a!w};<!w}5aO1fa!w}6<!w}+Z!w}5a!w}'a!w}8<!w}=c!w}2\!{U8L!x$'?!x$@!v54=!v5@b!v5;=!v55bO1fb!v56=!v5+[!v55b!v5'b!v58=!v5=d!v52]!{4>@!v2=!{2Y[Q9L!{2gc!{2790!#7{$!w\<d!w\;@!w\5eO1fe!w\6@!w\+^!w\5e!w\'e!w\8@!w\=g!w\2`!zk8M!w_'C!w_>!uT4A!uT5fO1ff!uT6A!uT+_!uT5f!uT'f!uT8A!uT=h!uT2a!z2>D!uQ;!z0Y_Q9M!z0gg!z075pfC!v{5hO1fh!v{6D!v{+b!v{5i!v{'i!v{8D!v{=k!v{2d!yQ8N!v~'G!v~<!tz/E!tz+c!tz5j!tz'j!tz8E!tz=l!tz2e!t'$S9O!xz9H!tz9!xxYcQ9N!xxgk!xx0!vL$G!#RV%O!vE0l!vE'l!vE8H!vE=o!vE2h!xA8P!vE'K!vE:!t</I!t<=p!t<2i!}T>L!t97!wVYgQ9P!wVgo!wV295fK!uc=s!uc2l!uc>O!uc9]Q7y!#TECUfQfMO7S9QO4Q7y!vA08?!uSLsO1O2S9R!$1g%hQ6NQ!%\}D!$iw-72Q6:!tq8WfSfO!#g=$SO!$5F09SO!$5F/!sG$8=!s>$!$5F=!%9uLt!w{%!uK$!$MO&8@O!%2p,8@O!%MfG5o!uS&6:!uS/XfTfPO7S9T!u0&T!u03!tzLu!tz08xQ!#Z]EmQ5_fu!z&2n!z&7!#[&FXfT!#f''9G!#9x-90!$/X$!#A&;w!#A&%!#:T03!#:T4xO1fx!#:T%!#5/'!#ZH+r!#8U4y!#56&y!#56'!#VD7}!u}2v!}%>9!#3fC8=!x^8_f[f7O7O!$;OL|!xE%i2o3Htr!t8$oi2p3Hdt!s3$pi2q3Hav!s3$qi2r4Hou!sA%ri2s3Hdn!s3$si2t3Hi!s3%ti2u3Heq!s3$ufO!t?+!s-4!s%2!yiE|Q5_p+01E!vm2}!yl[gfcQ5_f7f6f5f4f3!$6U%8!z#&!yH-6JQ5_f8!sQ1O!#Xv0!zS0Q5_f9!sW1O!#Y-?p+01G!zi7Q5_f:!sr1O!#YA4p+01HO1!s,%!{&1Q5_f;!si1O!#YW'p+01B!{@4p+01I!{C&!s2+!{F$!#9X&Q5_f<!s}1O!#Yp<p+01!$4_1p+01F!#=l7U!{q&Q5_f@f?f>f=!t9'O8!#:/:!yl+g!y|2!ymD!yh%9U!yHHofkQ5_f0!tc/f8!yH,!uo7P!uo5I!uo8V!uo-4fBfA!uu,!uo;!~uEq!#70$2!vi1!u$$!#30Kp+01!$%a%!#3+$!~;%i2v3sinpB012v!w0JD!v3&L!v35E!}}[nfjQ!&-W+!w_/f7!waAO!tT5H!wa8W!wa,!t6+!we-f;!zXE!~X@NO4O3S9X!zvRGQ9W!vAH!xt%!u1+0!xz4!vA<R!vA5!$1T&Y!vD3Z!vD64fC!{1,!{,]sfo!s|/2!|'2!{3RQ!{37w3sd!{3%w!wEJF!vB&N!vB5G!{3[pfl!u_-Q9X!#5V1!wq>Q!tU5!$;M6S9[!wn5!z]AR!z]%\!#4C-!{XK!#:@-P!#:@$PO2O3S9]!{TRIQ9[!vbH!yC1!uQAQO4O3f0!yd2!w&<T!w&5!$4c$S9^!w,3_!w,SU!w,%`f4fD!|E'!|A]ufq!tHLS!tH%af2!}c0!|eRS!|e7x4sout!|f$x!xWJHQ9V!xWHrfn!uYLP!#J[$]!#7Z/!xX>S!xX5L!|\8b!xUST!w3%c!|/6T!|/%T!|/%d!#6:+!||>!#Yp$Y!#CF2R!#CF,!$<x%S9e!sU$!wKHKQ9b!wKH!y~29a!uN6S!uN%S!#WN$!yx0!wG<V!wG5!$2o&f!#MR7!wGLW!wG%g!tw6W!tw%W!wG%hf4fE!}B%!}>]wfs!v>0`!tE6U!tE%U!tE%if2!~]-!};RU!};7y3sav!}:$y!xmJJQ9Z!xmHtfp!uU0\!uU6R!uU%R!#S%$e!#99,!xn>U!xn5!$?V&j!}:3k!xqSV!xq%l!t{6V!t{%V!wR%m!|l$f!|l3V!|l-!$7<%S9n!#7]&!}d@5~!};MMQ9k!wLH!y{59i!u0$j!u03U!u0-!$>I%!z'&0!wVAX!wV5!$9E$S9o!}FaY!wS%p!wS6Y!wS%Y!wS%q!#Qk+R!#Qk7Y!uS-!$5U%S9rfGfFfEf4!}z]yfu!v}0gQ9h!tZ,!$AV$S9s!t]3W!t]-W!t]'t!#3Y%2!~:U!sj$S9u!~=3z3sd!#<Q$z!yoJLQ9_!yoHvfr!up0cQ9d!yo$^!uc3T!uc-T!yo&BfAf@!#F{&!yp<!$EF/9s!~;3v!yfSX!yf%w!yf6X!yf%X!yf%x!u@$o!u@3X!u@-X!w}'y!yZ$D!tb&z!~?;5g!#ej5!%PS'OQ7VfxO2ft!vs0!#45&9mg03CgS9{!/6E$!tm$!%w{$YO1S9|O2fDQ15fCQ!s2$B!#Jv+5g!{-/f!#f[>!yV%!%^B$!&1K&5oQ5oO2S9}O!%6e,9}O!%6e61G!t1%!z^/pQ5m!uj>zO2fv!uj0!wd'9xQ9{!/+h$!ue$y!uQ%FQ15fE!s2%D!u]'1!w_$!uM$!$xH+!|66XO!#i#,g03E:Q9v!%^$%5!uX$F!#[x2!#:9$8Q5}Q9vO2f2Q5}g03Fbf0!s?,zO2Q2Lg03H:S9~g03INS:0!uM0pQ9qQ!#3y&!yC%:1O1S:2O1!sb%JnS:3Q1KQ90Q!sA%!&Tp&1Q:2Q5|Q5}Q1KQ:4O3O3O!#x;&!u[-!{=&!{C4Z!{C%Z!uB%{!-|$$!&\i/!v>&!$@Y$3f0Q9~Q!u71!|g@[!}z$!tG5[!tG%[!tG$!#5m'T!#7I7[!|k-!$?<$2fIfHfG!xS%1!vE$Q!v@+!tiK\!ti:\!ti%\!ti1U!ti8\!ti-\!ti&JfIfH!x6&5O1S:6!ws,0Q:5O1!wx-6!wx&!u7W]!u7:]!u7%]!u71V!u78]!u7-!$@l%fKfJfI!u7&7O1S:8!u707!u708!#g`&!z/I^!tj%^!z/'J!z/;^!z/+!v6T_!v6:_!tJ%_!v61X!v68_!v6-!$=\$2fMfLfK!z2'!v0-!tfK`!tf:`!tf%`!tf1Y!tf8`!tf-`!tf&NfMfL!wv&9!wc/90Q:9!%v^$!#Dx&!sA+!ti1aO4O3S::!s;$!x:Kb!u-%bO2S:;O3S:<Q9{f0!x@;!$;}$3i2{3sa!&cN${Q1L!sL+9{Q::O1S:=!#[+-!tY7!t7$!uB<b!uB%>O1S:?!tY3!u<+!sp&;f0!}8%O3i2|1l!te$|!te/!sX2!ut+a!ut%aO2S:@Q:=O3O3S:A!u2<!%bV&!tX<Q!t|$3!#9}'|Q1F!uu2:AO2O2!wW3:@O3!tO$S:Bg03LL!s>+Q:=O4O6g03Lj!v{$g03NDQ::Q2LQ97fM!#69$!-xg$!/`&$f!-l7&!s%P3N!%<@&!s$=S:!%Wt$!/1>$:>O2f5Q97fO!tS/P!tS%PQ!sS'LQ11fQQ!&Uw$20Q24f0!sC&!yY%f0!xx<e!xx%Df4O6!t1+Q:D!/2/$:D!t3+!&T_/p+01fO1O2S:E!~E'!~e$Q:EO3S:FeQ:F!su,!tK;g!tK%G!t;&G!t;$!sZBhO4O3O2f1!sNBi!sN%Q24!sI<jO4O3!tB&!/N\%!sQ;lO4O!/#4%!/B5$012@!s+$]!&Xc$n2!&yM&012!s/&!&TD$i2}4Had!&TR$}!sZ$}i2~2_H!s2$~!sf=O2O6!~>5:B!#3@6!$KN$3efMf0O6i305Heq!#3I$30i315Hadwf!s5$!&Ze%n21!u$6012]i324HadV!sT$2!sT?212oi333H!/lD$3!#;+5!#FBByO2!#Om3!#3M%hQ9{fC!#FB't!#F6$EQ15fD!s2%C!#FB09uO3eQ9}!-y^,!#Q19x!#JJ39mQ!#Vi&!s{+g03O^!s`%!sX$!sU<fh!yD&!#:x%!%?G-!%?0m3<Q8q!//m%!%>m+1w!%>m$:H!/2tPs!w'$|O2!sq,:H!t8&8qQ3<O3!/0|,!%?3_2Q!%?%/0Q1!%?%'9|!#=f$f1!#=c'8uf3O2O!%?#A4p!#Tj$!#Ul+!#4M/WO1O!}q$U!%?3'>O!}o%!&}-$uf?f9!$,q$!s<0Af8!s<6@f7!s<6?f6!s<6>f5f6!s<2p!s+$q!s+$r!s+$s!s+$!#V_$u!s+$!0%g${i343st!s]$34i353sti!s3$!w+%!&e;$!-f@$!-Y>$v!$0;4i365zs_ini377zs_donei386zs_outi39;zs_avail!s5$::zs_totalini3;;!s4'!sC$<8zs_adleri3=;zs_datatypen0112101018113613713813913:13;13<13=fKfCf?!$l}$f2O7Q8@!/+4-!$<'2Q!&_m%!$>d%!&QY$!#Y86VfRfNO7S:IO1Q6:g03Q<S:JQ!s6%w!s-&B!s-%5z!s-&m!s-$O7S:KO!$?A0:KO!$?A/!sG$8=!s>$!%LOY9RO3e!uYD!$A?$:IO2S:L!tc3L!tc2L!tc&L!$@~[!tc%6=!wKA>!tk09QO2S:M!tk3M!tk2M!tk&M!$Bkir!#:q%!$9v@jQ5_fr!#J|+QQ1@fk!#~g9fI!~a0p!#<j11!#;P2!}k%!sLHr!sLHs!sLHt!sLCi3>4Hbw3!~u$>!szHu!#=^1!sL9l!sr7!wo%!sL-m!sLHn!sL=i3?1epB213?!z=0!$NdKAQ!%mI/7_!%Ul1!$+F&!$O&R8g!}j3!taP!$?y$!s+,8QO1Q90!s-%5p!s-%6E!s-$g03R_S:N!s;%7`Q:!sN&95!s-$O8S:O!se%!s-$5p!s-%8PQ:N!s1%7\!s-%:!sI&95!s-$O8S:P!s`&P!v<%6E!s1%:N!s9&\!s6&!sI&95!s-$!vUzS!sx[70!#4V?7!%e\6!&&2$!%dUG8DQ!&$N4!&#F'!%bB2CO1S:QO1S:R!%bB/CO2S:!%t:+Q8TQ!sM%T!%bB/!&#d%!sJ%:T!%bB/CO!%bB,:RO1Q:S!%bB&!sB$_!s1'!vK+!%bBj!&$ZD!w&7BO!%aDq8LO3eQ8N!x^O!wg27oO1S:UO1S:V!wg/7oO2S:W!wg1!sM$X!wg/7o!wg0X!wg/!sB$!wg,VO1Q:W!wg&!sB%_Q!&AO+!wg'!%x>x7rQ7s!%k<G!&Az&!%k<6!sB%!%k<;7qO!&0C/:Y!{{97qO1S:ZO1S:[!w:0qO2S:\!w:1!sM$]!w:0q!w:0]!w:0q!w:0[O1Q:\!w:'q!w:,q!%k?~!%k?$!tu'!#A2'!v=$!#A2,!t^%=!s>$!#A2=1S:^!%w6T!w4-pO1S:_O1S:`!w40pO2S:a!w41!sM$b!w40p!w40b!w40p!w40`O1Q:a!w4'p!w4,p!%wl~!%wlP7t!#H-8!#8d20!}\,!|o]!{g+!su&qO2O!&9+8!xQR!sv&pO2!v<uS:ceQ:ce!&922G!~r5!0%U$!&=E$:dO2S:eQ1|O2g03TAS:fQ:eO1O6!&J}6n!#3j-!sb%g!sb$Q:fQ:g!s]$7v!#8#B!#5#Gd!#5#=d!#5#@dO!%y=5!wC&d!x;5!~g:d!~g3d!~g2d!~g&d!&EdA!&BfC7iQ7j!v4Ih!v4>h!v4Ah!v4>h!{I<!v43h!v43h!v42h!v4&h!%z6a!v,Hg!v,>g!v,Ag!v,>g!v,Lg!v,3g!v,2g!v,&g!v,^!~jPlO3S:heQ:h!#6/:fQ!&]mM7l!#6x;!un&!#X1%7eQ!&a$3!t6T6g!#3B,7b!s3-6AQ7WO1Q8o!#jG'!t];!&/517]!y;%!y=-!&-]27]!#sO$!&\-$]!&^1Z7!0il$:i!t?D:i!t?-:i!&]`:>!&]`[7E!vm$FQ7RO1g03T_Q7P!#Qy'!&%v%!#_Q4<Q7=!#r^1!&{A%:jO!#r[%f=Q:jO3S:keQ:k!#i}6!'H?D!'Gj+!#i/@2B!'HJ/!'GMF6`Q12Q1E!0`W2f0f?fB!#r4+212f!sP%Q7ZO2eO:O6Q76!x3$g03V<Q5if<!''4B!vK'3O2O;!zX9<Q!''L:1|!&|r%!''B5:lO1S:m!&|jF:l!z5%n!z5En!z5/n!{N:5nQ:m!&|jF!tG'o!tGE!&gz-:!&gz4!s?&l!s?3!s4<0!{dF!#VP/71!#3S-;!#dB@9!wp&6rO1S:pQ6:O!#9r36r!uj0O!''@&6r!vV+!'8:4:p!x?%5nQ6w!si$!se%!'&f&!sc$6r!xz3qO1S:r!xzHq!wY%s!wYEs!wY/s!xz>r!xzH!tG&t!tGEt!tG/t!xz;q!xzj6zO3S:ueQ:u!#:f06y!s\B!#l??xQ!'D$M!st%!#:{/6d!#p&B!w,2!#p--!'Mb87Q5_f?!#4^38Q!'?u2:vO1Q6vQ!s-$5iQ6w!s1%6B!s9&z!s-&m!s-$O7S:w!xE3!{H,!&j'&:wO1S:xO1S:yO!#A;+!#r9':x!tD&x!'Dl0!s>%B!s-%5z!s-%:yO7O!'Dl&:x!y;4!s?&w!s?4!#n0J?!#:t$!xU=!{L3C!t?$vO2S:{!v'F{O1S:!&pU+!{m6|!{m$!u?&|!#>A3!s?&!'GFN!uD%!'Ql4!u#'!tX%1KO2S:}!s-$g03WVQ:}!#OV$M!zQR!'U5D6Q5_f>!zQ47!zQ3O2S:~!vtF~O1S;0!vt>;0!vt-;!'-$4!#8/'!vA3~!vA/!'XI$!'U0+:~!wp,~!sz3!z?Z>!#uI%!w6%!w<66Y!#3X>Z!xY$V!#3X-T!s3/!#xD-64!xGA4!u]$!'lf@0Q5_f8!x841!#3c3;1O2S;2!#<92;1!#N-%!'v=$;2!xM3;1!xE1?Q;1!#9l>!z:$!t;%3!yPE;3O1S;4!yP?4!yP/4!yPL!tL'!s}&KQ!'y+,:J!uM&!t%%!'y-+;3!t9,3!ygA!#;/0!s4?!z9L8O!vU$5O3S;6eQ;6!#5Y05h!vy'!sx>;5O3ei3@3LS!$7v$@i3A1B!s1$A!+-?%60Q5lf6Q!+-$,!zG:!tA%5v!+'LM5!#~q&5!#<83g03X!'h=$Df4O3!s_24!s_&i3B2H!u#%Bi3C4Hnbp!s4$Ci3D5Hroom!s5$Di3E3Hxn!s3$EpB012_o").
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Locate zr_deflate_l0_shape.
Print Assumptions zr_deflate_l0_shape.
Locate deflate_stored_l0.
Print Assumptions deflate_stored_l0.
